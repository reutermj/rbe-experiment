module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has a server run one action, which four workers could run, and the worker that has it is killed, three times. The server
gives the action up then, and Bazel does not ask again: the build fails with the server's message, though the fourth worker is
there and would run the action. After a status that Bazel asks again after, the build would succeed.

Run as `lost_workers_test RBE BAZEL`. -/

/-- Waits until `done`, for at most a minute. -/
partial def waitFor (what : String) (done : IO Bool) (tries : Nat := 6000) : IO Unit := do
  if ← done then return
  check (tries > 0) s!"waited in vain for {what}"
  IO.sleep 10
  waitFor what done (tries - 1)

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun _ _ => return #["--workers=127.0.0.1:0"]) fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let names := ["one", "two", "three", "four"]
    -- Each with what kills it.
    let workers : List (String × IO Unit) ← names.mapM fun (name : String) => do
      let worker ← IO.Process.spawn {
        cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", "--jobs=1"] }
      return (name, worker.kill)
    try
      -- The action takes two seconds, which is time enough to find the worker that has it.
      let building ← IO.asTask (prio := .dedicated) <| s.run "lost" #["build", s!"--remote_executor={s.address}",
        "--spawn_strategy=remote", "--noremote_local_fallback", "//:slow0"]
      let mut left := workers
      for i in [0:3] do
        let has ← IO.mkRef none
        waitFor s!"a worker to have the action, time {i}" do
          for (name, _) in left do
            -- A worker's directory is there once it has begun.
            let count ← try actionsIn (s.tmp / name) catch _ => pure 0
            if count == 1 then has.set (some name)
          return (← has.get).isSome
        let some (name, kill) := left.find? (some ·.1 == (← has.get)) | throw (.userError "no worker has it")
        kill
        left := left.filter (·.1 != name)
      let ran ← IO.ofExcept (← IO.wait building)
      check (ran.exitCode != 0) s!"the build succeeded, so the action was asked for again:\n{ran.log}"
      check (ran.log.contains "3 workers went away while they ran this") s!"the build does not say why it failed:\n{ran.log}"
      -- Had Bazel asked again, the worker that is left would have run the action, and the build would have succeeded.
      IO.println "three workers were killed, and the build failed: the action was not asked for again"
    finally
      for (_, kill) in workers do
        try kill catch _ => pure ()
