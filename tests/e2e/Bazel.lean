module

public import Init.System.IO
import impl.Files

/-! Runs our server and Bazel for the end-to-end tests. -/

public section

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- A workspace, the server, and the Bazel to build with. -/
structure Setup where
  tmp : System.FilePath
  bazel : String
  /-- The server's, `grpc://…`. -/
  address : String
  /-- Our program, and the next line that the server prints. -/
  rbe : String
  line : IO String
  /-- All that the server has written to standard error so far, such as its log. -/
  errors : IO String

def Setup.workspace (s : Setup) : System.FilePath := s.tmp / "workspace"

/-- What a run of Bazel came to. -/
structure Ran where
  exitCode : UInt32
  /-- What it printed for people. -/
  log : String
  /-- And for programs. -/
  out : String
  /-- The outputs in `bazel-bin`, by path, if it built all there was to build. -/
  outputs : Array (String × ByteArray)

/-- Every file and link below `dir`, by path, with its contents, or what the link holds. -/
private partial def files (dir : System.FilePath) (path : String := "") : IO (Array (String × ByteArray)) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    let path := s!"{path}/{entry.fileName}"
    match (← entry.path.symlinkMetadata).type with
    | .dir => out := out ++ (← files entry.path path)
    | .symlink => out := out.push (path, (← Files.readLink entry.path).toUTF8)
    | _ => out := out.push (path, ← IO.FS.readBinFile entry.path)
  return if path.isEmpty then out.qsort (·.1 < ·.1) else out

/-- Runs `bazel` with these arguments, a command and what follows it, and an output base called `name`, so that a new one knows nothing of
earlier runs. -/
def Setup.run (s : Setup) (name : String) (args : Array String) : IO Ran := do
  -- Bazel's own Java is compiled no further than the first tier, and has a small heap: these builds are tiny, and several tests run
  -- at once, so the second compiler and a heap for a large build cost more than half of the processor time and give nothing back.
  let startup := #["--nohome_rc", "--nosystem_rc", "--noworkspace_rc",
    s!"--output_user_root={s.tmp / "root"}", s!"--output_base={s.tmp / name}",
    "--host_jvm_args=-XX:TieredStopAtLevel=1", "--host_jvm_args=-Xmx600m"]
  let bazel (args : Array String) := IO.Process.output {
    cmd := s.bazel, args := startup ++ args, cwd := s.workspace
    env := #[("HOME", s.tmp.toString), ("BAZELISK_SKIP_WRAPPER", "1")] }
  let result ← bazel (args ++ #["--symlink_prefix=/", "--color=no", "--curses=no", "--remote_download_all"])
  -- Before anything can fail: a Bazel server left behind would outlive the test.
  let bin ← bazel #["info", "bazel-bin"]
  let outputs ← if result.exitCode == 0 then files bin.stdout.trimAscii.toString else pure #[]
  discard <| bazel #["shutdown"]
  -- Remote cache trouble is only a warning to Bazel.
  check (!result.stderr.contains "Remote Cache:") s!"the {name} build had trouble:\n{result.stderr}"
  return { exitCode := result.exitCode, log := result.stderr, out := result.stdout, outputs }

/-- Ends a program that a test started, and waits until it is gone. Without the wait the test can return while the program's end is
still being noted by Lean's thread for such events, and that thread aborts the test if it gets there once the exit has begun. -/
def stop {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  try child.kill catch _ => pure ()
  discard <| child.wait

/-- What Bazel's log of what it ran, which `--execution_log_json_file` has it write, says under a name, for each action that it
says it of: the texts between quotes. -/
def spawnsSay (log name : String) : List String :=
  ((log.splitOn s!"\"{name}\": \"").drop 1).map fun rest => (rest.splitOn "\"").head!

/-- The milliseconds in a duration as that log writes it, such as `2s` or `2.004s`, or 0 if it is none. -/
def milliseconds (duration : String) : Nat :=
  let digits (s : String) : String := (s.takeWhile Char.isDigit).toString
  let parts := duration.splitOn "."
  let thousandths := ((digits (parts.getD 1 "") ++ "000").take 3).toString
  (digits parts.head!).toNat?.getD 0 * 1000 + thousandths.toNat?.getD 0

/-- Whether a command that sleeps two seconds took about that: a tenth less counts, as the worker's clock is not the one that
`sleep` goes by, and ten minutes are too many. -/
def sleptTwoSeconds (duration : String) : Bool := milliseconds duration ≥ 1800 && milliseconds duration < 600000

/-- Whether the one action of that log slept two seconds where it ran, by what its result says of that: Bazel takes the time from
the result's `ExecutedActionMetadata`, if that names a worker, and leaves it out if it is nothing. And whether it began in our
days, which is the time at which the result says that the command started. -/
def ranForTwoSeconds (log : String) : Bool :=
  let took := spawnsSay log "executionWallTime"
  let began := spawnsSay log "startTime"
  took.length == 1 && took.all sleptTwoSeconds && began.length == 1 && began.all (·.startsWith "20")

/-- Runs `test` for `SERVER BAZEL`, with a workspace of these files, and a server that has some arguments more, which may start other
programs with ours first. -/
def endToEnd (args : List String) (workspace : List (String × String))
    (more : (tmp : System.FilePath) → (rbe : String) → IO (Array String)) (test : Setup → IO Unit) : IO UInt32 := do
  let [server, bazel] := args | IO.eprintln "usage: SERVER BAZEL"; return 2
  let bazel ← IO.FS.realPath bazel
  let some tmp ← IO.getEnv "TEST_TMPDIR" | IO.eprintln "TEST_TMPDIR is not set"; return 2
  let tmp : System.FilePath := tmp
  IO.FS.createDirAll (tmp / "workspace")
  for (name, text) in workspace do IO.FS.writeFile (tmp / "workspace" / name) text
  let rbe := server
  let args ← more tmp rbe
  let server ← IO.Process.spawn {
    cmd := rbe, args := #["server", "--listen=127.0.0.1:0"] ++ args, stdout := .piped, stderr := .piped }
  -- What it writes to standard error is read as it comes, so that it never waits for a reader, and is shown with the test's own.
  let errors ← IO.mkRef ""
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      let line ← server.stderr.getLine
      if line.isEmpty then break
      errors.modify (· ++ line)
      IO.eprint line
  try
    let address := ((← server.stdout.getLine).trimAscii.toString.splitOn " ").getLast!
    check (address.startsWith "grpc://") s!"no address from the server: {address}"
    test { tmp, bazel := bazel.toString, address, rbe, line := server.stdout.getLine, errors := errors.get }
    check ((← server.tryWait).isNone) "the server stopped"
    return 0
  catch e =>
    IO.eprintln e
    return 1
  finally
    stop server
