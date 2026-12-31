module

import impl.Pool

/-! Actions that come while workers go, and requests that ask for too much. Which action goes first is proved, and `impl.ScheduleTest` has
it as a story. -/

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

/-- A machine that takes part in actions for several, with one line. -/
def machine (p : Pool) (name location : String) (token : String := name) : IO Pool.Line :=
  p.join token.toUTF8 "" s!"2 cpu, 1 {Platform.nodeKind name}" (some { name, address := s!"{name}.example", location })

/-- Whether an action may begin, once that is known. -/
def begins (work : Pool.Work) : IO (Task (Except IO.Error Bool)) := IO.asTask (prio := .dedicated) work.begin

def begun (what : String) (t : Task (Except IO.Error Bool)) : IO Bool := do
  for _ in [0:1000] do
    if ← IO.hasFinished t then return ← IO.ofExcept t.get
    IO.sleep 10
  throw (.userError s!"it neither begins nor is called off: {what}")

def severalMachines : IO Unit := do
  let p ← Pool.new (nodeWait := 200)
  let a ← machine p "a" "spine1/ultra1"
  let b ← machine p "b" "spine1/ultra1"
  let c ← machine p "c" "spine1/ultra2"
  -- Something runs on one machine. An action for the two machines of an ultraserver has the other at once, and does not begin there until
  -- it has both.
  let single ← run p [("devices", s!"1 cpu + 1 {Platform.nodeKind "a"}")]
  let alone ← take "an action for one machine" a
  let both ← run p [("nodes", "2"), ("nodes-within", "ultra")]
  let onB ← take "the machine with nothing to do" b
  let beginsB ← begins onB
  IO.sleep 100
  check (!(← IO.hasFinished beginsB)) "it began on one machine before it had the other"
  check (!(← IO.hasFinished both)) "it has an answer already"
  -- A third machine is not in its way, and one for a single machine goes there.
  let other ← run p [("nodes", "1")]
  let onC ← take "the third machine" c
  check (← begun "one machine" (← begins onC)) "one machine was called off"
  check (onC.env.contains ("RBE_NODES", "c.example")) s!"{onC.env}"
  c.finish done
  check ((← status "one machine" other).1 == RPC_OK) "it failed"
  -- Once the first machine has nothing else to do, both begin, and each knows which one it is.
  a.finish done
  check ((← status "the single one" single).1 == RPC_OK) "it failed"
  let onA ← take "the machine that was busy" a
  check (← begun "the second machine" (← begins onA)) "it was called off"
  check (← begun "the first machine" beginsB) "it was called off"
  check (onA.env.contains ("RBE_NODE_COUNT", "2") && onA.env.contains ("RBE_NODES", "a.example b.example"))
    s!"{onA.env}"
  check (onA.env.contains ("RBE_NODE_RANK", "0") && onB.env.contains ("RBE_NODE_RANK", "1")) s!"{onA.env} {onB.env}"
  a.finish done
  check (!(← IO.hasFinished both)) "it has an answer before all machines are done"
  b.finish done
  check ((← status "two machines" both).1 == RPC_OK) "it failed"
  -- A machine that is refused leaves no worker behind that would get actions: in too many places, or with a name that another has.
  let deep := "a/b/c/d/e/f/g/h/i"
  check (← (machine p "d" deep).toBaseIO).isOk.not "a machine in nine places"
  check (← (p.join "other".toUTF8 "" s!"2 cpu, 1 {Platform.nodeKind "a"}"
    (some { name := "a", address := "a.example", location := "" })).toBaseIO).isOk.not "two machines of one name"
  for _ in [0:6] do
    let plain ← run p []
    let work ← take "an action for any worker" a
    a.finish done
    check ((← status "any worker" plain).1 == RPC_OK) "it failed"
  -- Nor does it change the order of those that wait.
  let q ← Pool.new
  let only ← machine q "a" ""
  let asks := ["2 cpu", "1 cpu + 1 cpu", "cpu + cpu", "1 cpu, 1 cpu"]
  let waiting ← asks.mapM fun devices => do
    let t ← run q [("devices", devices)]
    IO.sleep 20
    pure t
  let first ← take "the first" only
  check (← (q.join "other".toUTF8 "" s!"2 cpu, 1 {Platform.nodeKind "a"}"
    (some { name := "a", address := "a.example", location := "" })).toBaseIO).isOk.not "two machines of one name"
  only.finish done
  for devices in asks.drop 1 do
    let work ← take s!"the one that asks for {devices}" only
    check (work.job.action == action [("devices", devices)]) s!"not {devices} next"
    only.finish done
  for t in waiting do check ((← status "in order" t).1 == RPC_OK) "it failed"
  discard <| pure first

  -- A machine that goes once the action has begun stops it on the other, and the client may ask again.
  let r ← Pool.new
  let x ← machine r "x" ""
  let y ← machine r "y" ""
  let running ← run r [("nodes", "2")]
  let onX ← take "the first machine" x
  let onY ← take "the second machine" y
  let beginsX ← begins onX
  let beginsY ← begins onY
  check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it did not begin"
  check (!(← onY.stopped)) "it was stopped without a reason"
  x.fail true
  for _ in [0:500] do
    if ← onY.stopped then break
    IO.sleep 10
  check (← onY.stopped) "it was not stopped when a machine went"
  y.finish { executed := { status := RPC_ABORTED } }
  check ((← status "a machine went later" running).1 == RPC_UNAVAILABLE) "another status once a machine went"

  -- More than any ultraserver has is given up after the time to wait, and asking for devices too is refused.
  check ((← status "three in two" (← run p [("nodes", "3"), ("nodes-within", "ultra")])).1 == RPC_UNAVAILABLE)
    "three machines in an ultraserver of two"
  check ((← status "devices too" (← run p [("nodes", "2"), ("devices", "1 cpu")])).1 == RPC_INVALID_ARGUMENT)
    "devices of machines that it has to itself"
  -- Whoever leaves before it has all machines has none of them any more.
  let single ← run p [("devices", s!"1 cpu + 1 {Platform.nodeKind "a"}")]
  discard <| take "an action for one machine" a
  let caller ← Execution.Caller.new
  let both ← run p [("nodes", "3")] caller
  let onB ← take "a machine with nothing to do" b
  let beginsB ← begins onB
  let onC ← take "the other machine with nothing to do" c
  let beginsC ← begins onC
  caller.leave
  check (!(← begun "after the caller left" beginsB) && !(← begun "after the caller left" beginsC)) "it began for nobody"
  b.finish done
  c.finish done
  check ((← status "nobody waits" both).1 == RPC_INTERNAL) "another status for one that nobody waits for"
  let next ← run p [("nodes", "2"), ("nodes-within", "ultra")]
  let onB ← take "the machine once more" b
  let beginsB ← begins onB
  -- A machine that goes away takes the action with it, and the other machine is free again.
  a.fail true
  check (!(← begun "after a machine went" beginsB)) "it began without a machine"
  b.finish done
  check ((← status "a machine went" next).1 == RPC_UNAVAILABLE) "another status for one whose machine went"
  -- The single one waits for its machine to come back.
  check (!(← IO.hasFinished single)) "it ran without its machine"
  let last ← run p [("nodes", "2")]
  let onB ← take "what is left" b
  let onC ← take "what is left" c
  let beginsB ← begins onB
  let beginsC ← begins onC
  check ((← begun "b" beginsB) && (← begun "c" beginsC)) "the machines that are left"
  b.finish done
  c.finish done
  check ((← status "two that are left" last).1 == RPC_OK) "it failed"

/-- An action waits for machines that are not there yet, for a while. -/
def waitsForMachines : IO Unit := do
  let p ← Pool.new (nodeWait := 5000)
  let x ← machine p "x" ""
  let t ← run p [("nodes", "2")]
  IO.sleep 300
  check (!(← IO.hasFinished t)) "it did not wait for the second machine"
  let y ← machine p "y" ""
  let onX ← take "the first machine" x
  let onY ← take "the machine that came" y
  let beginsX ← begins onX
  let beginsY ← begins onY
  check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it did not begin once the machine had come"
  x.finish { executed := { status := RPC_OK }, succeeded := true }
  y.finish { executed := { status := RPC_OK }, succeeded := true }
  check ((← status "two machines, one late" t).1 == RPC_OK) "it failed"
  -- And no longer than that.
  let q ← Pool.new (nodeWait := 100)
  discard <| machine q "x" ""
  let before ← IO.monoMsNow
  check ((← status "a machine that never comes" (← run q [("nodes", "2")])).1 == RPC_UNAVAILABLE) "another status"
  check ((← IO.monoMsNow) - before < 5000) "it waited too long"

/-- An action under which machines go away is not run again and again. -/
def notAgainAndAgain : IO Unit := do
  let p ← Pool.new
  let mut y ← machine p "y" ""
  for i in [0:Strikes.most] do
    let x ← machine p "x" "" s!"x{i}"
    let t ← run p [("nodes", "2")]
    let onX ← take "the machine that will go" x
    let onY ← take "the other machine" y
    let beginsX ← begins onX
    let beginsY ← begins onY
    check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it did not begin"
    x.fail true
    y.finish { executed := { status := RPC_ABORTED } }
    check ((← status s!"a machine went, time {i}" t).1 == RPC_UNAVAILABLE) "another status when a machine went"
  -- The fourth time it is not run: no machine gets it.
  let x ← machine p "x" "" "x-last"
  let (code, message) ← status "after three machines went" (← run p [("nodes", "2")])
  check (code == RPC_INTERNAL && message.startsWith "not run") s!"it was run again: {code} {message}"
  -- Another action is.
  let other ← run p [("nodes", "1")]
  let onY ← take "another action" y
  check (← begun "y" (← begins onY)) "another action did not begin"
  y.finish { executed := { status := RPC_OK }, succeeded := true }
  check ((← status "another action" other).1 == RPC_OK) "another action failed"
  discard <| pure x
  -- One for a single worker, too: once three have gone under it, the next that asks is told so at once.
  let q ← Pool.new
  let t ← run q [("devices", "2 cpu")]
  for i in [0:3] do
    let w ← join q s!"w{i}" "2 cpu"
    discard <| take s!"worker {i}" w
    w.fail true
  check ((← status "three workers went" t).1 == RPC_INTERNAL) "another status after three workers"
  let w ← join q "w-last" "2 cpu"
  let (code, message) ← status "after three workers went" (← run q [("devices", "2 cpu")])
  check (code == RPC_INTERNAL && message.startsWith "not run") s!"it was run again: {code} {message}"
  discard <| pure w

/-- A machine that goes before the action began there is no reason not to run the action: it cannot be why. -/
def notStruckBeforeItBegins : IO Unit := do
  let p ← Pool.new
  let y ← machine p "y" ""
  for i in [0:Strikes.most] do
    let x ← machine p "x" "" s!"early{i}"
    let t ← run p [("nodes", "2")]
    discard <| take "the machine that will go" x
    -- The other machine has not said that it is ready, and so it has not begun anywhere.
    x.fail true
    let onY ← take "the machine that stays" y
    check (!(← onY.begin)) "it began though a machine had gone"
    y.finish Pool.Steps.abandoned
    check ((← status s!"a machine went early, time {i}" t).1 == RPC_UNAVAILABLE) "another status when a machine went early"
  let x ← machine p "x" "" "early-last"
  let t ← run p [("nodes", "2")]
  let onX ← take "the new machine" x
  let onY ← take "the machine that stayed" y
  let beginsX ← begins onX
  let beginsY ← begins onY
  check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it was not run after machines went before it began"
  x.finish { executed := { status := RPC_OK }, succeeded := true }
  y.finish { executed := { status := RPC_OK }, succeeded := true }
  check ((← status "after machines went early" t).1 == RPC_OK) "it failed after machines went before it began"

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
    severalMachines
    waitsForMachines
    notAgainAndAgain
    notStruckBeforeItBegins
    readme
    IO.println "all as expected"
    -- Threads that still wait do not keep the process.
    IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
