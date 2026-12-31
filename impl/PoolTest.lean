module

import impl.Pool

/-! Actions that come while workers go, and requests that ask for too much. Which action goes first is proved, and
`impl.ScheduleTest` has it as a story. -/

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- An action with these platform properties. It does not get run here. -/
def action (properties : List (String × String)) : ByteArray :=
  let digest := Messages.putDigest .empty { hash := Sha256.hash .empty, size_bytes := 0 }
  let platform := properties.foldl (init := ByteArray.empty) fun out (name, value) =>
    Messages.putBytes out 1 (Messages.putBytes (Messages.putBytes .empty 1 name.toUTF8) 2 value.toUTF8)
  Messages.putBytes (Messages.putBytes (Messages.putBytes .empty 1 digest) 2 digest) 10 platform

abbrev Answer := Task (Except IO.Error Execution.Performed)

def run (p : Pool) (properties : List (String × String)) (caller : Option Execution.Caller := none) : IO Answer := do
  let caller ← caller.getDM Execution.Caller.new
  IO.asTask (prio := .dedicated) (p.run caller (action properties))

/-- The status and message of an answer, which has ten seconds to come. -/
def status (what : String) (t : Answer) : IO (rpc_code × String) := do
  for _ in [0:1000] do
    if ← IO.hasFinished t then
      let performed ← IO.ofExcept t.get
      return (performed.executed.status, performed.executed.message)
    IO.sleep 10
  throw (.userError s!"no answer: {what}")

def join (p : Pool) (token : String) (has : String) : IO Pool.Line := p.join token.toUTF8 "" has

/-- What a line gets, which has ten seconds to come. -/
def take (what : String) (l : Pool.Line) : IO Pool.Work := do
  let tries ← IO.mkRef 0
  l.take (pure ()) do
    IO.sleep 10
    tries.modify (· + 1)
    check ((← tries.get) < 1000) s!"no action: {what}"
    return false

/-- Nothing comes for a line, whose connection is then gone. -/
def takesNothing (what : String) (l : Pool.Line) (wait : IO Unit := pure ()) : IO Unit := do
  match ← (l.take (pure ()) (do wait; return true)).toBaseIO with
  | .ok _ => throw (.userError s!"got an action: {what}")
  | .error _ => return

def done : Execution.Performed := { executed := { status := RPC_OK } }

def goneWorkers : IO Unit := do
  -- An action that comes just after the only line of a worker is gone waits for the next worker.
  let p ← Pool.new
  let a ← join p "a" "1 cpu"
  takesNothing "a line that is gone" a
  let t ← run p []
  let b ← join p "b" "1 cpu"
  discard <| take "the next worker" b; b.finish done
  check ((← status "after a worker had gone" t).1 == RPC_OK) "it failed"

  -- One line goes while the other runs something: the worker does not come back with devices that are taken.
  let p ← Pool.new
  let a ← join p "a" "2 gpu"
  let b ← join p "a" "2 gpu"
  let t ← run p [("devices", "1 gpu")]
  let work ← take "one of two lines" b
  takesNothing "the other line" a
  check (← (join p "a" "2 gpu").toBaseIO).isOk.not "a worker that was lost came back as the same"
  -- What still runs there can finish.
  b.finish done
  check ((← status "on a line that was left" t).1 == RPC_OK) "it failed"
  takesNothing "a line of a worker that is gone" b

  -- Whoever leaves while the worker goes away has an answer, and nobody else gets the action.
  for i in [0:200] do
    let p ← Pool.new
    let a ← join p "a" "1 cpu"
    let caller ← Execution.Caller.new
    let t ← run p [] caller
    let work ← take "a caller who leaves" a
    let left ← IO.asTask (prio := .dedicated) (caller.leave)
    a.fail true
    discard <| IO.wait left
    check ((← status s!"a caller who left, {i}" t).1 == RPC_INTERNAL) "another status"

def limits : IO Unit := do
  let p ← Pool.new
  let refused (what : String) (properties : List (String × String)) : IO Unit := do
    let (status, message) ← status what (← run p properties)
    check (status == RPC_INVALID_ARGUMENT) s!"{what}: status {status.toInt}"
    check (message.length < 300) s!"{what}: a message of {message.length} characters"
  refused "an action of 60 MB" [("devices", "cpu" ++ String.join (List.replicate 15000000 "+cpu"))]
  refused "a long request" [("devices", "cpu" ++ String.join (List.replicate 1000 "+cpu"))]
  refused "a long number" [("devices", "".pushn '7' 500 ++ " cpu")]
  refused "a long type" [("within", "".pushn 'x' 5000)]
  refused "many properties" (List.replicate 101 ("a", "b"))
  refused "long properties" [("a", "".pushn 'x' 12000)]

  -- However many names come by, there is room for more.
  let a ← join p "a" "2 cpu"
  for i in [0:200] do
    let names := (List.range 15).map fun j => s!" + 0 n{i * 15 + j}"
    let t ← run p [("devices", "1 cpu" ++ String.join names)]
    discard <| take "many names" a; a.finish done
    check ((← status "many names" t).1 == RPC_OK) "it failed"
  let b ← join p "b" "4 gpu"
  let t ← run p [("devices", "2 gpu")]
  let work ← take "a kind that came late" b
  check (work.devices.splitOn " " |>.length |> (· == 2)) s!"devices: {work.devices}"
  b.finish done
  check ((← status "a kind that came late" t).1 == RPC_OK) "it failed"

  -- Nobody can have very many different requests wait.
  let callers ← (List.range Pool.Steps.maxDifferent).mapM fun i => do
    let caller ← Execution.Caller.new
    -- Without a worker, on another platform than the others.
    return (caller, i)
  let q ← Pool.new
  let waiting ← callers.mapM fun (caller, i) => run q [("devices", s!"{i + 1} cpu")] (some caller)
  -- Some of these may come too late themselves, as others have their place meanwhile.
  let mut refusedOne := false
  for _ in [0:1000] do
    let caller ← Execution.Caller.new
    let t ← run q [("devices", "1 other")] (some caller)
    IO.sleep 10
    caller.leave
    if (← status "one request too many" t).1 == RPC_RESOURCE_EXHAUSTED then refusedOne := true; break
    if ← waiting.anyM fun t => IO.hasFinished t then refusedOne := true; break
  check refusedOne "there is no limit on different requests"
  for (caller, _) in callers do caller.leave
  for t in waiting do
    let (status, message) ← status "a caller who left" t
    check (status == RPC_INTERNAL || status == RPC_RESOURCE_EXHAUSTED) s!"status {status.toInt}: {message}"

  -- What waits before any worker comes does not take all names from those that come.
  let r ← Pool.new
  let many ← (List.range 20).mapM fun i => do
    let caller ← Execution.Caller.new
    let kinds (part : Nat) := " + ".intercalate <| (List.range 16).map fun j => s!"1 k{i}-{part}-{j}"
    return (caller, ← run r [("devices", ", ".intercalate ((List.range 6).map kinds))] (some caller))
  while !(← many.anyM fun (_, t) => IO.hasFinished t) do IO.sleep 10
  let c ← join r "c" "2 gpu"
  let t ← run r [("devices", "2 gpu")]
  discard <| take "beside many names" c; c.finish done
  check ((← status "beside many names" t).1 == RPC_OK) "it failed"
  for (caller, _) in many do caller.leave

/-- Kind `gpu1` would have a device `gpu10`, and so would `gpu`. -/
def names : IO Unit := do
  let p ← Pool.new
  match ← (join p "a" "11 gpu, 1 board(1 gpu1)").toBaseIO with
  | .ok _ => throw (.userError "two devices may have one name")
  | .error _ => discard <| join p "a" "11 gpu, 1 board1(1 gpu)"

/-- What the README has. -/
def readme : IO Unit := do
  let p ← Pool.new
  let a ← join p "a" "board(8 cpu, 2 pair(2 gpu))"
  let t ← run p [("devices", "2 gpu in pair, 1 gpu + 2 cpu"), ("within", "board")]
  let work ← take "the example" a
  check (work.devices == "gpu2 gpu3;cpu0 cpu1 gpu0") s!"RBE_DEVICES={work.devices}"
  a.finish done
  check ((← status "the example" t).1 == RPC_OK) "it failed"

public def main : IO UInt32 := do
  try
    goneWorkers
    limits
    names
    readme
    IO.println "all as expected"
    -- Threads that still wait do not keep the process.
    IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
