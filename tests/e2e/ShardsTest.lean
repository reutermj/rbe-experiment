module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has two workers run all actions of `tests.e2e.Workspace`, with the storage on three shards. Then one shard ends
and comes back empty: results that need a blob of it are not given out, and the build runs those actions again.

Run as `shards_test RBE BAZEL`. -/

/-- A shard, and where it listens. -/
def startShard (rbe listen : String) : IO (IO.Process.Child { stdout := .piped } × String) := do
  let shard ← IO.Process.spawn { cmd := rbe, args := #["shard", s!"--listen={listen}"], stdout := .piped }
  return (shard, ((← shard.stdout.getLine).trimAscii.toString.splitOn " ").getLast!)

public def main (args : List String) : IO UInt32 := do
  let shards ← IO.mkRef #[]
  let more (_ : System.FilePath) (rbe : String) : IO (Array String) := do
    for _ in [0:3] do
      let shard ← startShard rbe "127.0.0.1:0"
      shards.modify (·.push shard)
    return #["--workers=127.0.0.1:0", s!"--shards={",".intercalate ((← shards.get).map (·.2)).toList}"]
  let code ← endToEnd args workspace more fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let workers ← ["one", "two"].mapM fun (name : String) => IO.Process.spawn {
      cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", "--jobs=2"] }
    try
      let build (name : String) : IO Ran := do
        let ran ← s.run name #["build", "//...", s!"--remote_executor={s.address}", "--spawn_strategy=remote",
          "--noremote_local_fallback"]
        check (ran.exitCode == 0) s!"the {name} build failed:\n{ran.log}"
        return ran
      let first ← build "first"
      check (first.log.contains s!"{actions} remote") s!"not every action ran remotely:\n{first.log}"
      let second ← build "second"
      check (second.log.contains s!"{actions} remote cache hit") s!"not every action was cached:\n{second.log}"
      check (first.outputs == second.outputs) "the outputs differ"

      let some (one, listen) := (← shards.get)[0]? | throw (.userError "no shards")
      one.kill
      discard <| one.wait
      let again ← startShard s.rbe listen
      shards.modify (·.setIfInBounds 0 again)
      let third ← build "third"
      check (!third.log.contains s!"{actions} remote cache hit") s!"results without their blobs:\n{third.log}"
      let same := (third.outputs.filter first.outputs.contains).size
      check (0 < same && same < third.outputs.size) s!"{same} of {third.outputs.size} outputs are the same"
      IO.println s!"with one shard of three empty, {same} of {third.outputs.size} outputs are the same"
    finally
      for w in workers do try IO.Process.Child.kill w catch _ => pure ()
  for (shard, _) in ← shards.get do try shard.kill catch _ => pure ()
  return code
