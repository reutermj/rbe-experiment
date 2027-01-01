module

import impl.Combine
import Std.Data.HashMap

/-! One result of those of several machines: which status it has, and what is joined. -/

open Messages Execution

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- Blobs in memory. -/
def blobs : IO Blobs := do
  let all ← IO.mkRef (∅ : Std.HashMap ByteArray ByteArray)
  let key (d : Digest) := putDigest .empty d
  return {
    get := fun d => return (← all.get)[key d]?
    has := fun d => return (← all.get).contains (key d)
    put := fun d data => do all.modify (·.insert (key d) data); return true }

/-- What a machine says that exited with a code and wrote something. -/
def exited (b : Blobs) (code : UInt32) (wrote : String) : IO Performed := do
  let stdout := digestOf wrote.toUTF8
  discard <| b.put stdout wrote.toUTF8
  return { executed := { result := encodeActionResult { exitCode := code, stdout := some stdout } }
           succeeded := code == 0 }

def stopped (status : rpc_code) : Performed := { executed := { status, message := "why" } }

public def main : IO UInt32 := do
  let b ← blobs
  let combine (all : Array Performed) := Combine.results (pure b) all
  let ok ← exited b 0 "fine"
  let bad ← exited b 3 "bad\n"
  -- All succeed, and what they wrote is there, in their order.
  let both ← combine #[ok, ok]
  check (both.succeeded && both.executed.status == RPC_OK) "two that succeeded"
  let some outputs := Combine.decodeResult both.executed.result | throw (.userError "no result")
  let some wrote ← b.get outputs.stdout.get! | throw (.userError "nothing written")
  check (String.fromUTF8! wrote == "==== machine 0 of 2 ====\nfine\n==== machine 1 of 2 ====\nfine\n")
    (String.fromUTF8! wrote)
  -- The exit code of the one that failed, also if the others were stopped for it.
  for all in [#[ok, bad], #[stopped RPC_ABORTED, bad, stopped RPC_ABORTED]] do
    let failed ← combine all
    check (!failed.succeeded && failed.executed.status == RPC_OK) "one failed"
    check (exitCode failed.executed.result == some 3) "another exit code"
  -- What kept a machine from an exit code is the status, and not that the others were stopped for it.
  for all in [#[stopped RPC_ABORTED, stopped RPC_DEADLINE_EXCEEDED], #[ok, stopped RPC_DEADLINE_EXCEEDED],
      #[stopped RPC_ABORTED, bad, stopped RPC_DEADLINE_EXCEEDED]] do
    let late ← combine all
    check (!late.succeeded && late.executed.status == RPC_DEADLINE_EXCEEDED) s!"status {late.executed.status}"
  let all ← combine #[stopped RPC_ABORTED, stopped RPC_ABORTED]
  check (!all.succeeded && all.executed.status == RPC_ABORTED) "all were stopped"
  -- The worker and the times are those of one machine: the one whose error it is, or else the first.
  let ranBy (name : String) (p : Performed) : Performed := { p with ran := some { worker := name, readings := { workerStart := 7 } } }
  let named (all : Array Performed) : IO (Option String) := return (← combine all).ran.map (·.worker)
  check ((← named #[ranBy "a" ok, ranBy "b" ok]) == some "a") "two that succeeded are not the first one's"
  check ((← named #[ranBy "a" ok, ranBy "b" bad]) == some "a") "an exit code is not the first one's"
  check ((← named #[ranBy "a" ok, ranBy "b" (stopped RPC_DEADLINE_EXCEEDED)]) == some "b") "an error is not its machine's"
  check ((← named #[ranBy "a" ok, ranBy "b" (stopped RPC_ABORTED), ranBy "c" (stopped RPC_DEADLINE_EXCEEDED)]) == some "c")
    "the error of the third is not its machine's"
  check ((← named #[ranBy "a" (stopped RPC_ABORTED), ranBy "b" bad, ranBy "c" ok]) == some "a") "an exit code of three"
  check ((← named #[ranBy "a" ok]) == some "a" && (← named #[ok, ranBy "b" ok]) == none) "one alone, or a first that says nothing"
  check ((← combine #[ranBy "a" ok, ranBy "b" ok]).ran == (ranBy "a" ok).ran) "other times than the first one's"

  -- Lines of dashes are a test's own, unless Bazel's script wrote what is above them.
  check (Combine.bazelsLines "a\n----------\nb\n".toUTF8 == 0) "a test's own dashes"
  let script := "exec ${PAGER:-/usr/bin/less} \"$0\" || exit 1\nExecuting tests from //:t\n" ++ "".pushn '-' 77 ++ "\n"
  check (Combine.bazelsLines (script ++ "rest\n").toUTF8 == script.utf8ByteSize) "Bazel's lines"
  return 0
