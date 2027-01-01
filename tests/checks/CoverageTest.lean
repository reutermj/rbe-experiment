module

public import Init.System.IO

/-! Fails if a file of the server is not in `spec/COVERAGE.md`, or is there with nothing behind it: a file of claims that is not there, or a
test that its package's `BUILD.bazel` does not have. A file that is proved in part needs both. Run as `coverage_test COVERAGE.md FILE...`,
with every Lean file below `impl/` but for proofs and the assembly. With `--expect=FILE` before that, it succeeds just if its complaints are
the lines of that file, in any order: that is how `//tests/checks:coverage_fails_test` shows that it complains.

With `--checks=FILE` before the list, and after `--expect`, it also fails if a file that is no test is not among the modules of a
`#check_api` in that file, which is `tests/checks/Checks.lean`: a proof that is missing in such a file would only be a warning.
So that no file gets out of that by being called a test, a test is a file whose name ends in `Test.lean`.

The build file is read as text, since a test cannot ask Bazel for its targets: a test is a `lean_test(` whose next line names it, as
Gazelle and `buildifier` write it. -/

/-- Whether a path has the form of a file of claims: a Lean file below `spec/claims/`, with no way out of it. -/
def claimsFile (path : String) : Bool :=
  path.startsWith "spec/claims/" && path.endsWith ".lean" && !(path.splitOn "/").contains ".."

/-- Whether a label such as `//impl:pool_test` is a test that its package's build file has. -/
def named (label : String) : IO Bool := do
  let [package, name] := (label.drop 2).toString.splitOn ":" | return false
  if !label.startsWith "//" then return false
  let build := System.FilePath.mk package / "BUILD.bazel"
  if !(← build.pathExists) then return false
  return ((← IO.FS.readFile build).splitOn s!"lean_test(\n    name = \"{name}\",").length > 1

/-- The modules that the `#check_api` commands of a file name: each command begins a line, and goes up to the next empty line. -/
def checked (text : String) : List String :=
  ((("\n" ++ text).splitOn "\n#check_api ").drop 1).flatMap fun rest =>
    (((rest.splitOn "\n\n").head!.replace "\n" " ").splitOn ",").map (·.trimAscii.toString)

public def main (args : List String) : IO UInt32 := do
  let option (name : String) (args : List String) : Option String × List String := match args with
    | first :: rest => if first.startsWith name then (some (first.drop name.length).toString, rest) else (none, args)
    | [] => (none, args)
  let (expect, args) := option "--expect=" args
  let (checks, args) := option "--checks=" args
  let manifest :: files := args | IO.eprintln "usage: coverage_test [--expect=FILE] COVERAGE.md FILE..."; return 2
  let mut rows : Array (String × String × String) := #[]
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    let cells := (line.splitOn "|").map (·.trimAscii.toString)
    if let [_, file, kind, by_, _] := cells then
      if file.startsWith "impl/" then rows := rows.push (file, kind, by_)
  let mut wrong := #[]
  for file in files do
    match rows.find? (·.1 == file) with
    | none => wrong := wrong.push s!"{file} is not in {manifest}: say what it rests on"
    | some (_, kind, by_) =>
      if !["proved", "in part", "tested", "unproved", "test"].contains kind then
        wrong := wrong.push s!"{file}: '{kind}' is not proved, in part, tested, unproved or test"
      if kind == "test" && !file.endsWith "Test.lean" then
        wrong := wrong.push s!"{file} is a test, and its name does not end in Test.lean"
      if kind != "test" && by_.isEmpty then wrong := wrong.push s!"{file} is {kind}, and not by anything"
      if kind == "proved" then
        for claims in (by_.splitOn ",").map (·.trimAscii.toString) do
          if !claimsFile claims then wrong := wrong.push s!"{file} is proved by {claims}, which is no Lean file below spec/claims/"
          else if !(← System.FilePath.pathExists (System.FilePath.mk claims)) then
            wrong := wrong.push s!"{file} is proved by {claims}, which is not there"
      if kind == "tested" || kind == "unproved" || kind == "in part" then
        let by_ := (by_.splitOn ",").map (·.trimAscii.toString)
        if !by_.any (·.startsWith "//") then wrong := wrong.push s!"{file} is {kind}, and no test is named"
        if kind == "in part" && by_.all (·.startsWith "//") then
          wrong := wrong.push s!"{file} is {kind}, and no file of claims is named"
        for test in by_ do
          if test.startsWith "//" then
            if !(← named test) then wrong := wrong.push s!"{file} is {kind} by {test}, which is no test of that package"
          else if kind == "in part" && !claimsFile test then
            wrong := wrong.push s!"{file} is {kind} by {test}, which is no Lean file below spec/claims/"
          else if !(← System.FilePath.pathExists (System.FilePath.mk test)) then
            wrong := wrong.push s!"{file} is {kind} by {test}, which is not there"
      if let some checks := checks then
        let module := ((file.dropEnd 5).toString.replace "/" ".")
        if kind != "test" && !(checked (← IO.FS.readFile checks)).contains module then
          wrong := wrong.push s!"{file} is not checked for missing proofs: add {module} to a `#check_api` of {checks}"
  let mut seen : Array String := #[]
  for (file, _, _) in rows do
    if seen.contains file then wrong := wrong.push s!"{file} is in {manifest} twice"
    else if !files.contains file then wrong := wrong.push s!"{file} is in {manifest}, and is no file of the server"
    seen := seen.push file
  for w in wrong do IO.eprintln w
  match expect with
  | none => return if wrong.isEmpty then 0 else 1
  | some expected =>
    let expected := ((← IO.FS.readFile expected).splitOn "\n").filter (· != "") |>.toArray
    let same := wrong.qsort (· < ·) == expected.qsort (· < ·)
    if !same then IO.eprintln s!"these are not the complaints of {expected.size} lines that were to come"
    return if same then 0 else 1
