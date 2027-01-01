module

public import spec.claims.Combine.Rules
public import impl.Execution

/-! One result for an action that ran on several machines. To the client it is one action, which succeeded if it did on each machine.

- What it ended with, an exit code or an error, is decided in `spec.claims.Combine.Rules`. Once it fails on one machine, the others are
  stopped (`impl.Pool`). If it ends with an exit code, what they wrote until then is still there. If it ends with an error, the result is
  that of the machine whose error it is.
- Standard output and standard error are those of all machines, one after the other, each below a line that says which machine it is. So is
  an output file called `test.log`. Bazel does not show the first lines of what a test wrote, up to one of dashes, so these are there once,
  before all else.
- What a test leaves in `TEST_UNDECLARED_OUTPUTS_DIR`, which Bazel has as an output directory called `test.outputs`, is there for each
  machine, in `machine0`, `machine1` and so on. The list of these files that Bazel's script writes, `test.outputs_manifest/MANIFEST`, has
  them all, with these names.
- All other outputs are those of the first machine. So is an archive of what a test left, if Bazel is told to make one
  (`--zip_undeclared_test_outputs`).
- The worker that the result names, and its times, are those of one machine: the one whose error it is, or else the first.

What it ended with is proved to be as `spec.claims.Combine` says. The rest is tested. -/

public section

namespace Combine

open Messages Execution

/-- An `ActionResult`, as far as `encodeActionResult` writes one. -/
def decodeResult (data : ByteArray) : Option Outputs := do
  let fs ← fields data
  return {
    files := ← (repeated fs 2).mapM fun f => do
      let f ← fields f
      return (← String.fromUTF8? (lastBytes f 1), ← decodeDigest (← submessage f 2), lastVarint f 4 != 0)
    directories := ← (repeated fs 3).mapM fun d => do
      let d ← fields d
      return (← String.fromUTF8? (lastBytes d 1), ← decodeDigest (← submessage d 3))
    symlinks := ← (repeated fs 12).mapM fun s => do
      let s ← fields s
      return (← String.fromUTF8? (lastBytes s 1), ← String.fromUTF8? (lastBytes s 2))
    exitCode := (lastVarint fs 4).toUInt32
    stdout := ← (submessage fs 6).mapM decodeDigest
    stderr := ← (submessage fs 8).mapM decodeDigest }

/-- The line above what one machine wrote. -/
def header (machine count : Nat) : ByteArray := s!"==== machine {machine} of {count} ====\n".toUTF8

private abbrev Try := ExceptT (rpc_code × String) IO

private def stored (blobs : Blobs) (what : String) (data : ByteArray) : Try Digest := do
  let large := data.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat
  let digest := digestOf data
  if !large then if ← blobs.put digest data then return digest
  -- With what it ends is `Statuses.notStored`'s to say, as for the outputs of one machine.
  throw (Statuses.notStored large, if large then s!"{what} of all machines together is larger than max_cas_blob_size_bytes"
    else s!"no memory for {what} of all machines")

/-- How many bytes at the start of what a test wrote are Bazel's, which it does not show: up to a line of dashes that is one of the first
three, if the first is the one that Bazel's script writes. -/
def bazelsLines (log : ByteArray) : Nat := Id.run do
  -- As `test-setup.sh` begins it, so that no other lines of dashes are taken for it.
  let first := "exec ${PAGER:-/usr/bin/less}".toUTF8
  if log.extract 0 first.size != first then return 0
  let mut start := 0
  for _ in [0:3] do
    let some stop := (List.range (min log.size (start + 1000) - start)).find? fun i => log[start + i]! == 10
      | return 0
    if stop ≥ 10 && (List.range stop).all (fun i => log[start + i]! == 45) then return start + stop + 1
    start := start + stop + 1
  return 0

/-- What all machines wrote somewhere, one after the other. Nothing if none wrote anything. -/
private def joined (blobs : Blobs) (what : String) (parts : Array (Option Digest)) : Try (Option Digest) := do
  if parts.all (·.isNone) then return none
  let mut out := ByteArray.empty
  for (part, machine) in parts.zipIdx do
    let data ← match part with
      | none => pure ByteArray.empty
      | some digest => do
        let some data ← blobs.get digest | throw (RPC_INTERNAL, s!"{what} of machine {machine} is not stored")
        pure data
    let skip := bazelsLines data
    if out.isEmpty then out := data.extract 0 skip
    out := out ++ header machine parts.size
    let data := data.extract skip data.size
    out := out ++ data
    if data.size > 0 && data[data.size - 1]! != 10 then out := out.push 10
    if out.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat then break
  return some (← stored blobs what out)

/-- Whether an output directory is the one for what a test left, and whether a file is the list of that. -/
def isUndeclared (path : String) : Bool := path == "test.outputs" || path.endsWith "/test.outputs"
def isManifest (path : String) : Bool :=
  path == "test.outputs_manifest/MANIFEST" || path.endsWith "/test.outputs_manifest/MANIFEST"

def machineName (machine : Nat) : String := s!"machine{machine}"

/-- A directory with what each machine left in one, by `machineName`. -/
private def besides (blobs : Blobs) (path : String) (parts : Array (Option Digest)) : Try Digest := do
  let mut roots : Array (String × Digest) := #[]
  let mut children : Array ByteArray := #[]
  for (part, machine) in parts.zipIdx do
    let some digest := part | continue
    let some tree ← blobs.get digest | throw (RPC_INTERNAL, s!"{path} of machine {machine} is not stored")
    let some fs := fields tree | throw (RPC_INTERNAL, s!"{path} of machine {machine} is malformed")
    let root := lastBytes fs 1
    roots := roots.push (machineName machine, digestOf root)
    children := (children.push root) ++ repeated fs 2
  let root := encodeDirectory { files := #[], directories := roots.qsort (·.1 < ·.1), symlinks := #[] }
  stored blobs path (encodeTree root children)

/-- The lists of what the machines left, as one, with the names that these files have then. -/
private def manifests (blobs : Blobs) (path : String) (parts : Array (Option Digest)) : Try Digest := do
  let mut out := ""
  for (part, machine) in parts.zipIdx do
    let some digest := part | continue
    let some data ← blobs.get digest | throw (RPC_INTERNAL, s!"{path} of machine {machine} is not stored")
    let some text := String.fromUTF8? data | throw (RPC_INTERNAL, s!"{path} of machine {machine} is no text")
    for line in text.splitOn "\n" do
      if !line.isEmpty then out := out ++ s!"{machineName machine}/{line}\n"
  stored blobs path out.toUTF8

/-- Whether an output is one that is joined: Bazel's log of a test. -/
def isLog (path : String) : Bool := path == "test.log" || path.endsWith "/test.log"

/-- The result of an action from those of its machines, in their order. -/
def results (blobs : IO Blobs) (all : Array Performed) : IO Performed := do
  -- What it ended with is decided in `spec.claims.Combine.Rules`.
  let ended := all.toList.map fun p =>
    ({ status := p.executed.status, exit := (exitCode p.executed.result).getD 0 } : Ended)
  let decided := verdict ended
  -- Whose worker and times it has is decided there, too.
  let ran := told ended (all.toList.map (·.ran))
  let code ← match decided with
    | .status machine =>
      let e := all[machine]!.executed
      return { executed := { e with message := s!"on machine {machine} of {all.size}: {e.message}" }, ran }
    | .exited code => pure code
  if all.size ≤ 1 then return all[0]!
  let result : Except (rpc_code × String) Performed ← ExceptT.run <| show Try Performed from do
    let blobs ← blobs
    let outputs ← all.mapM fun performed => match decodeResult performed.executed.result with
      | some outputs => pure outputs
      | none => throw (RPC_INTERNAL, "a machine gave a malformed result")
    let some first := outputs[0]? | throw (RPC_INTERNAL, "no machine gave a result")
    -- What a test left on any machine, also if it left nothing on the first.
    let others := outputs.extract 1
    let moreFiles := (others.flatMap fun o => o.files.filter fun f =>
      isManifest f.1 && !first.files.any (·.1 == f.1)).foldl (init := #[]) fun (seen : Array _) f =>
        if seen.any (·.1 == f.1) then seen else seen.push f
    let moreDirectories := (others.flatMap fun o => o.directories.filter fun d =>
      isUndeclared d.1 && !first.directories.any (·.1 == d.1)).foldl (init := #[]) fun (seen : Array _) d =>
        if seen.any (·.1 == d.1) then seen else seen.push d
    let files ← (first.files ++ moreFiles).mapM fun (path, digest, executable) => do
      let parts := outputs.map fun o => (o.files.find? (·.1 == path)).map (·.2.1)
      if isManifest path then return (path, ← manifests blobs path parts, executable)
      if !isLog path then return (path, digest, executable)
      return (path, (← joined blobs path parts).getD digest, executable)
    let directories ← (first.directories ++ moreDirectories).mapM fun (path, digest) => do
      if !isUndeclared path then return (path, digest)
      return (path, ← besides blobs path (outputs.map fun o => (o.directories.find? (·.1 == path)).map (·.2)))
    let combined : Outputs := { first with
      files, directories
      exitCode := code
      stdout := ← joined blobs "standard output" (outputs.map (·.stdout))
      stderr := ← joined blobs "standard error" (outputs.map (·.stderr)) }
    return { executed := { result := encodeActionResult combined }, succeeded := code == 0, ran }
  match result with
  | .ok performed => return performed
  | .error (status, message) => return { executed := { status, message } }

end Combine
