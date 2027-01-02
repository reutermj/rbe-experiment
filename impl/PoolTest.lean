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

def run (p : Pool) (properties : List (String × String)) (caller : Option Execution.Caller := none)
    (affinity : Option Affinity.Said := none) : IO Answer := do
  let caller ← caller.getDM Execution.Caller.new
  IO.asTask (prio := .dedicated) (p.run caller (action properties) affinity)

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
  -- After ten seconds the line is taken for gone, which ends the wait: say which story it was.
  try
    l.take (pure ()) do
      IO.sleep 10
      tries.modify (· + 1)
      return (← tries.get) ≥ 1000
  catch e => throw (.userError s!"no action: {what} ({e})")

/-- Nothing comes for a line, whose connection is then gone. -/
def takesNothing (what : String) (l : Pool.Line) (wait : IO Unit := pure ()) : IO Unit := do
  match ← (l.take (pure ()) (do wait; return true)).toBaseIO with
  | .ok _ => throw (.userError s!"got an action: {what}")
  | .error _ => return

def done : Execution.Performed := { executed := { status := RPC_OK } }

def goneWorkers : IO Unit := do
  -- An action that comes just after the only line of a worker is gone waits for the next worker, which may be the same one, back.
  let p ← Pool.new
  let a ← join p "a" "1 cpu"
  takesNothing "a line that is gone" a
  let t ← run p []
  IO.sleep 200
  check (!(← IO.hasFinished t)) "it did not wait for a worker that went a moment ago"
  let b ← join p "b" "1 cpu"
  discard <| take "the next worker" b; b.finish done
  check ((← status "after a worker had gone" t).1 == RPC_OK) "it failed"

  -- But not for ever. Here the time is two seconds: an action that the worker had, one that waited, and one that comes after
  -- the worker went are all told that no worker is left, and may ask again. One that comes later is refused at once, for good,
  -- in the same words. Then a worker comes.
  let p ← Pool.new (grace := 2000)
  let only ← join p "only" "1 cpu"
  let had ← run p []
  discard <| take "the only worker" only
  let waited ← run p []
  IO.sleep 100
  let went ← IO.monoMsNow
  only.fail false
  let came ← run p []
  for (what, t) in [("the one that the worker had", had), ("the one that waited", waited), ("the one that came after", came)] do
    let (code, message) ← status what t
    check (code == RPC_UNAVAILABLE && message.contains "no worker without platform properties is there")
      s!"another status or other words when the workers did not come back: {what}: {code.toInt} {message}"
  check ((← IO.monoMsNow) - went ≥ 2000) "they were answered before the time was over"
  let before ← IO.monoMsNow
  let (code, message) ← status "once the time was over" (← run p [])
  check (code == RPC_FAILED_PRECONDITION && message.contains "no worker without platform properties is there")
    s!"another status or other words once the time was over: {code.toInt} {message}"
  check ((← IO.monoMsNow) - before < 2000) "it waited though the time was over"
  let again ← join p "again" "1 cpu"
  let t ← run p []
  discard <| take "a worker that came at last" again; again.finish done
  check ((← status "with a worker again" t).1 == RPC_OK) "it failed"

  -- The only worker that could run an action goes, and a smaller one stays. What the large one had, what waited for it and what
  -- comes for it meanwhile wait until the time is over, and are told then that no worker is there. The small one works on.
  let p ← Pool.new (grace := 2000)
  let small ← join p "small" "1 cpu"
  let large ← join p "large" "2 cpu"
  let had ← run p [("devices", "2 cpu")]
  discard <| take "the large worker" large
  let waited ← run p [("devices", "2 cpu")]
  IO.sleep 100
  let went ← IO.monoMsNow
  large.fail false
  let came ← run p [("devices", "2 cpu")]
  let little ← run p [("devices", "1 cpu")]
  discard <| take "the small worker, while others wait for the large one" small; small.finish done
  check ((← status "on the small worker" little).1 == RPC_OK) "it failed on the worker that stayed"
  for (what, t) in [("the one that the worker had", had), ("the one that waited", waited), ("the one that came after", came)] do
    let (code, message) ← status what t
    check (code == RPC_UNAVAILABLE) s!"another status when the large worker did not come back: {what}: {code.toInt} {message}"
  check ((← IO.monoMsNow) - went ≥ 2000) "they were answered before the time was over for the large worker"
  -- After that, what only the large one could run is refused at once, as what no worker has, and the small one still works.
  check ((← status "for a worker that is forgotten" (← run p [("devices", "2 cpu")])).1 == RPC_INVALID_ARGUMENT)
    "another status for what no worker has any more"
  let little ← run p [("devices", "1 cpu")]
  discard <| take "the small worker, after all that" small; small.finish done
  check ((← status "on the small worker, after all that" little).1 == RPC_OK) "it failed on the worker that stayed"

  -- If the large one comes back first, what waited for it runs, and nothing gives up when the time is over.
  let p ← Pool.new (grace := 2000)
  let small ← join p "small" "1 cpu"
  let large ← join p "large" "2 cpu"
  takesNothing "the large worker, which goes" large
  let t ← run p [("devices", "2 cpu")]
  IO.sleep 200
  check (!(← IO.hasFinished t)) "it did not wait for the large worker that went a moment ago"
  let back ← join p "large again" "2 cpu"
  discard <| take "the large worker, back" back
  IO.sleep 2300
  check (!(← IO.hasFinished t)) "it was answered while the worker that came back ran it"
  back.finish done
  check ((← status "on the large worker that came back" t).1 == RPC_OK) "it failed"
  let t ← run p [("devices", "2 cpu")]
  discard <| take "the large worker, once the one that went is forgotten" back; back.finish done
  check ((← status "once the one that went is forgotten" t).1 == RPC_OK) "it failed"
  discard <| pure small

  -- A line of the large worker goes while another of its lines runs an action: the worker is lost, and that line has the action
  -- still. The worker is forgotten when its time is over. When the line fails after that, the action is told that no worker is
  -- there, at once, as none is left that could run it nor is one remembered: it does not wait for ever. The next that asks for
  -- the same is refused, as what no worker has.
  let p ← Pool.new (grace := 300)
  let small ← join p "small" "1 cpu"
  let first ← join p "large" "2 cpu"
  let second ← join p "large" "2 cpu"
  let t ← run p [("devices", "2 cpu")]
  discard <| take "a line of the large worker" first
  takesNothing "the other line of the large worker, which goes" second
  IO.sleep 900
  check (!(← IO.hasFinished t)) "it was answered while a line of the worker that went still ran it"
  first.fail true
  let before ← IO.monoMsNow
  let (code, message) ← status "after the line of a forgotten worker failed" t
  check (code == RPC_UNAVAILABLE) s!"another status when the line of a forgotten worker failed: {code.toInt} {message}"
  check ((← IO.monoMsNow) - before < 2000) "it waited though no worker was left nor remembered"
  check ((← status "the same once more" (← run p [("devices", "2 cpu")])).1 == RPC_INVALID_ARGUMENT)
    "another status for the same request once its worker is forgotten"
  discard <| pure small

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
  refused "no machine" [("nodes", "0")]
  refused "more machines than an action may have" [("nodes", "65")]
  refused "machines that are no number" [("nodes", "two")]
  refused "a place for machines, without machines" [("nodes-within", "rack")]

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
    return (caller, i)
  -- On a platform of their own, behind an action that has all devices of its worker. Each asks for other numbers of four kinds.
  let q ← Pool.new
  let busy ← join q "busy" "5 a, 5 b, 5 c, 5 d, 1 other"
  let all ← run q [("devices", "5 a + 5 b + 5 c + 5 d")]
  discard <| take "all devices" busy
  let asks (i : Nat) : String :=
    let n := i + 1
    " + ".intercalate <| [("a", n % 6), ("b", n / 6 % 6), ("c", n / 36 % 6), ("d", n / 216 % 6)].filterMap fun (kind, count) =>
      if count == 0 then none else some s!"{count} {kind}"
  let waiting ← callers.mapM fun (caller, i) => run q [("devices", asks i)] (some caller)
  -- Some of these may come too late themselves, as others have their place meanwhile.
  let mut refusedOne := false
  for _ in [0:1000] do
    let caller ← Execution.Caller.new
    let t ← run q [("devices", "1 a + 1 other")] (some caller)
    IO.sleep 10
    caller.leave
    if (← status "one request too many" t).1 == RPC_RESOURCE_EXHAUSTED then refusedOne := true; break
    if ← waiting.anyM fun t => IO.hasFinished t then refusedOne := true; break
  check refusedOne "there is no limit on different requests"
  discard <| pure all
  for (caller, _) in callers do caller.leave
  for t in waiting do
    let (status, message) ← status "a caller who left" t
    check (status == RPC_INTERNAL || status == RPC_RESOURCE_EXHAUSTED) s!"status {status.toInt}: {message}"

  -- Actions may give numbers to new names only while there are no more than 500, half of the names that there may be: the other
  -- half is for workers that come. Here a worker with 500 kinds holds that many names, and is busy, and 34 actions wait behind it
  -- that ask for its kinds, which are no new names. The worker alone would do for what follows: the actions are there to show that
  -- those that wait are in nobody's way. One that names a kind more is told that the names are too many, which is another refusal
  -- than that of devices that no worker has. A worker with 400 kinds of its own can still come, and its action runs, and so do
  -- those that waited.
  let r ← Pool.new
  let half := 500
  let c ← join r "c" (", ".intercalate ((List.range half).map fun i => s!"1 k{i}x"))
  let first ← run r [("devices", "1 k0x")]
  discard <| take "one device of the worker with many kinds" c
  let waiting ← (List.range (half / 15 + 1)).mapM fun i => do
    let kinds := (List.range 15).map fun j => s!" + 1 k{1 + (i * 15 + j) % (half - 1)}x"
    run r [("devices", "1 k0x" ++ String.join kinds)]
  IO.sleep 100
  for t in waiting do check (!(← IO.hasFinished t)) "an action did not wait behind the busy worker"
  let (code, message) ← status "a kind more than actions may name" (← run r [("devices", "1 k0x + 1 more")])
  check (code == RPC_RESOURCE_EXHAUSTED) s!"another status for a name too many: {code.toInt} {message}"
  let d ← join r "d" (", ".intercalate ((List.range (half * 4 / 5)).map fun i => s!"1 late{i}x"))
  let late ← run r [("devices", "1 late0x + 1 late7x")]
  discard <| take "kinds that came after actions had their half" d; d.finish done
  check ((← status "kinds that came after actions had their half" late).1 == RPC_OK) "it failed"
  c.finish done
  check ((← status "on the worker with many kinds" first).1 == RPC_OK) "it failed"
  for _ in waiting do
    discard <| take "what waited behind the busy worker" c; c.finish done
  for t in waiting do check ((← status "what waited behind the busy worker" t).1 == RPC_OK) "it failed after it waited"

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
  let p ← Pool.new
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

/-- An action is refused at once if there are not the machines for it, nor were of late. One that waits for a machine that went gives up
when the time for that is over, and has it if it comes back before. -/
def refusedWithoutMachines : IO Unit := do
  let p ← Pool.new (grace := 400)
  let x ← machine p "x" ""
  let before ← IO.monoMsNow
  check ((← status "two machines where there is one" (← run p [("nodes", "2")])).1 == RPC_UNAVAILABLE) "another status"
  check ((← IO.monoMsNow) - before < 2000) "it waited for a machine that never was"
  -- With both there, one action has them and the next waits for it. Then a machine goes: the one that waits does so for the
  -- time that the machine is remembered, and gives up then.
  let y ← machine p "y" ""
  let first ← run p [("nodes", "2")]
  let onX ← take "the first machine" x
  let onY ← take "the second machine" y
  let beginsX ← begins onX
  let beginsY ← begins onY
  check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it did not begin with both machines there"
  let second ← run p [("nodes", "2")]
  IO.sleep 200
  check (!(← IO.hasFinished second)) "it did not wait for machines that another has"
  let went ← IO.monoMsNow
  y.fail true
  check ((← status "a machine went while it waited" second).1 == RPC_UNAVAILABLE) "it did not give up when the time was over"
  check ((← IO.monoMsNow) - went ≥ 400) "it gave up before the time was over"
  x.finish { executed := { status := RPC_ABORTED } }
  discard <| status "the one that had the machines" first
  -- A machine that comes back in time is waited for, and then had.
  let q ← Pool.new (grace := 5000)
  let a ← machine q "a" ""
  let b ← machine q "b" ""
  b.fail false
  let waits ← run q [("nodes", "2")]
  IO.sleep 200
  check (!(← IO.hasFinished waits)) "it did not wait for a machine that went a moment ago"
  let back ← machine q "b" "" "b-again"
  let onA ← take "the machine that stayed" a
  let onB ← take "the machine that came back" back
  let beginsA ← begins onA
  let beginsB ← begins onB
  check ((← begun "a" beginsA) && (← begun "b" beginsB)) "it did not begin once the machine was back"
  -- A worker that was lost comes back too late under what it called itself, as another connection of it does, and is refused. Its machine
  -- is waited for as before, and given up when the time is over that began as it went.
  let l ← Pool.new (grace := 2000)
  discard <| machine l "a" ""
  let b ← machine l "b" ""
  let went ← IO.monoMsNow
  b.fail false
  let pair ← run l [("nodes", "2")]
  IO.sleep 100
  check (← try discard <| machine l "b" ""; pure false catch _ => pure true) "a worker that was lost is there again as the same one"
  check ((← status "its machine came back with a worker that is refused" pair).1 == RPC_UNAVAILABLE) "it did not give up in the end"
  check ((← IO.monoMsNow) - went ≥ 2000) "it gave up as a worker was refused, before the time was over"
  -- When a machine goes that one which waits cannot do without, the next behind it gets the machines that are free, and does
  -- not wait for the time to be over. Two ultraservers of two machines and one of one: the first action has one of the pairs,
  -- one for all five waits, and one for a pair waits behind that. Then the single machine goes.
  -- The time is long, so that it is not the look every ten seconds that gives the machines.
  let r ← Pool.new (grace := 200000)
  let pairs ← [("a", "ultra1"), ("b", "ultra1"), ("c", "ultra2"), ("d", "ultra2")].mapM fun (name, at_) => machine r name at_
  let single ← machine r "e" "ultra3"
  let first ← run r [("nodes", "2"), ("nodes-within", "ultra")]
  IO.sleep 200
  let all ← run r [("nodes", "5")]
  IO.sleep 100
  let next ← run r [("nodes", "2"), ("nodes-within", "ultra")]
  IO.sleep 200
  check (!(← IO.hasFinished all) && !(← IO.hasFinished next)) "they did not wait behind the first"
  let went ← IO.monoMsNow
  single.fail false
  -- Each machine of the two pairs has something to run now: the first action or the last. The one for all five waits still.
  for m in pairs do discard <| take "a machine of a pair, once the single one went" m
  check ((← IO.monoMsNow) - went < 5000) "the next one had its machines only later"
  check (!(← IO.hasFinished all)) "the one for all gave up before the time was over"
  discard <| pure (first, next)
  -- No more machines that went are remembered than a platform may have. One of a pair goes, and an action waits for it, for a
  -- time that does not end here. Then as many others come and go: the first is forgotten for the last of them, and the action
  -- is told so in that step, and not when the time is over.
  let f ← Pool.new (grace := 100000000)
  discard <| machine f "a" "ultra1"
  let b ← machine f "b" "ultra1"
  b.fail false
  let pair ← run f [("nodes", "2"), ("nodes-within", "ultra")]
  for i in [0:Nodes.maxNodes - 1] do (← machine f s!"t{i}" "").fail false
  IO.sleep 200
  check (!(← IO.hasFinished pair)) "it gave up while its machine was remembered still"
  let went ← IO.monoMsNow
  (← machine f "last" "").fail false
  let (code, message) ← status "its machine was forgotten early" pair
  check (code == RPC_UNAVAILABLE && message.contains "there are not the machines")
    s!"another answer when its machine was forgotten early: {code.toInt} {message}"
  check ((← IO.monoMsNow) - went < 5000) "it was told only at the next look at the time"
  -- A platform without any worker refuses at once, too, with machines or without. While the pool has not been there for as long
  -- as it remembers a worker, here three seconds, the workers may not have come yet, and whoever asks may ask again. After that
  -- they are refused for good. The time is long beside what the three answers take, also if the machine stalls.
  let q ← Pool.new (grace := 3000)
  let before ← IO.monoMsNow
  -- One platform has a worker that is no machine: what asks for machines there is answered as if it had no worker.
  let plain ← q.join "plain".toUTF8 (Platform.keyOf #[("pool", "plain")]) "1 cpu"
  let asks := [("no worker at all", [("devices", "1 cpu")]), ("a platform that nobody has", [("pool", "none")]),
    ("machines where there is none", [("nodes", "2")]), ("machines of a platform that nobody has", [("pool", "none"), ("nodes", "2")]),
    ("machines of a platform with a worker and no machine", [("pool", "plain"), ("nodes", "2")])]
  for (what, properties) in asks do
    let (early, message) ← status s!"{what}, at first" (← run q properties)
    check (early == RPC_UNAVAILABLE && message.contains "is there that could run this")
      s!"another status or other words for {what}, at first: {early.toInt} {message}"
  check ((← IO.monoMsNow) - before < 3000) "it waited for a worker that is not there, or the answers took too long for this story"
  IO.sleep (3100 - ((← IO.monoMsNow) - before)).toUInt32
  for (what, properties) in asks do
    let (late, message) ← status what (← run q properties)
    check (late == RPC_FAILED_PRECONDITION && message.contains "is there that could run this")
      s!"another status or other words for {what}, once the pool was there for long: {late.toInt} {message}"
  discard <| pure plain
  -- Once a machine is there, what asks for more than there are may ask again, however long the pool has been there.
  discard <| machine q "only" "spine1/ultra1"
  let (more, message) ← status "two machines where there is one, late" (← run q [("nodes", "2")])
  check (more == RPC_UNAVAILABLE && message.contains "there are not the machines") s!"another answer: {more.toInt} {message}"

/-- An action whose worker goes three times is given up, with a status after which Bazel does not ask again. Nothing is remembered of
it: whoever asks for it once more has it run. -/
def lostWorkers : IO Unit := do
  let p ← Pool.new
  let mut w ← join p "w0" "2 cpu"
  let t ← run p [("devices", "2 cpu")]
  for i in [0:MAX_LOST_WORKERS.toNat] do
    discard <| take s!"worker {i}" w
    -- The first time no worker is there when this one goes: the action waits for the next, as one that went is remembered.
    -- After that the next worker is there before this one goes.
    if i == 0 then w.fail true
    let next ← join p s!"w{i + 1}" "2 cpu"
    if i != 0 then w.fail true
    w := next
  let (code, message) ← status "three workers went" t
  check (code == RPC_FAILED_PRECONDITION && message.contains "workers went away while they ran this")
    s!"after three workers: {code} {message}"
  let again ← run p [("devices", "2 cpu")]
  discard <| take "the same action, asked for once more" w
  w.finish done
  check ((← status "the same action, asked for once more" again).1 == RPC_OK) "it failed when it was asked for once more"

/-- An action for several machines that loses one is `UNAVAILABLE`, however often, so that Bazel asks again: the fifth time the
machines stay, and it runs. -/
def lostMachines : IO Unit := do
  let p ← Pool.new
  let y ← machine p "y" ""
  for i in [0:4] do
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
  let x ← machine p "x" "" "x-last"
  let t ← run p [("nodes", "2")]
  let onX ← take "the new machine" x
  let onY ← take "the machine that stayed" y
  let beginsX ← begins onX
  let beginsY ← begins onY
  check ((← begun "x" beginsX) && (← begun "y" beginsY)) "it was not run after machines went"
  x.finish { executed := { status := RPC_OK }, succeeded := true }
  y.finish { executed := { status := RPC_OK }, succeeded := true }
  check ((← status "after machines went" t).1 == RPC_OK) "it failed after machines went"

/-- What the README has. -/
def readme : IO Unit := do
  let p ← Pool.new
  let a ← join p "a" "board(8 cpu, 2 pair(2 gpu))"
  let t ← run p [("devices", "2 gpu in pair, 1 gpu + 2 cpu"), ("within", "board")]
  let work ← take "the example" a
  check (work.devices == "gpu2 gpu3;cpu0 cpu1 gpu0") s!"RBE_DEVICES={work.devices}"
  a.finish done
  check ((← status "the example" t).1 == RPC_OK) "it failed"

/-- An action that says which setup it shares is for the workers that have its other properties: none has to have `affinity` or
`persistentWorkerKey`. The line that takes it has what it says, and so has the queue. -/
def sharedSetups : IO Unit := do
  let p ← Pool.new
  let plain ← join p "plain" "1 cpu"
  let said : Affinity.Said := { key := Affinity.sentKey "5f1a", mode := .exclusive }
  let t ← run p [("persistentWorkerKey", "5f1a"), ("affinity", "exclusive")] (affinity := some said)
  let work ← take "one with a key" plain
  check (work.job.affinity == some said) "the line does not have what the action says"
  plain.finish done
  check ((← status "one with a key" t).1 == RPC_OK) "it failed"
  let gpus ← p.join "gpus".toUTF8 (Platform.keyOf #[("pool", "gpus")]) "1 cpu"
  let t ← run p [("affinity", "preferred"), ("pool", "gpus")]
  let work ← take "one with a pool" gpus
  check (work.job.affinity == none) "the line has something that the action did not say"
  gpus.finish done
  check ((← status "one with a pool" t).1 == RPC_OK) "it failed"
  -- Other properties are still the worker's to have.
  check ((← status "one with another pool" (← run p [("affinity", "preferred"), ("pool", "other")])).1 == RPC_UNAVAILABLE)
    "run though no worker has its pool"
  -- An action for a machine of its own has it too, on that machine.
  let p ← Pool.new
  let n ← machine p "n" "spine1/ultra1"
  let t ← run p [("nodes", "1"), ("persistentWorkerKey", "5f1a"), ("affinity", "exclusive")] (affinity := some said)
  let work ← take "one for a machine" n
  check (work.job.affinity == some said) "the line of a machine does not have what the action says"
  check (← begun "one for a machine" (← begins work)) "it was called off"
  n.finish done
  check ((← status "one for a machine" t).1 == RPC_OK) "it failed"
  -- The queue has what an action says, too: one that says `exclusive` with another key goes to the second worker, though the first
  -- comes first and has room. If it were put there, no line of the second worker would get it.
  let p ← Pool.new
  let one ← join p "one" "2 cpu"
  let two ← join p "two" "2 cpu"
  let other : Affinity.Said := { key := Affinity.sentKey "77", mode := .exclusive }
  let first ← run p [("persistentWorkerKey", "5f1a"), ("affinity", "exclusive")] (affinity := some said)
  check ((← take "one with a key" one).job.affinity == some said) "the first worker did not get the first action"
  let second ← run p [("persistentWorkerKey", "77"), ("affinity", "exclusive")] (affinity := some other)
  check ((← take "one with another key" two).job.affinity == some other) "the second worker got something else"
  one.finish done
  two.finish done
  check ((← status "one with a key" first).1 == RPC_OK && (← status "one with another key" second).1 == RPC_OK) "one failed"

/-- Whoever is told that no worker could run their action, or that none has the devices for it, reads which platform properties
the action has, and what to do: only so much of them as an answer may repeat. -/
def words : IO Unit := do
  -- The pool is there for longer than it remembers a worker, so who comes for a platform without workers is refused for good.
  let p ← Pool.new (grace := 1)
  IO.sleep 5
  let told (what : String) (properties : List (String × String)) (code : rpc_code) (parts : List String) : IO String := do
    let (status, message) ← status what (← run p properties)
    check (status == code) s!"{what}: status {status.toInt}: {message}"
    for part in parts do check (message.contains part) s!"{what}: nothing of '{part}' in: {message}"
    check (message.length ≤ Pool.Steps.maxWords && !message.contains "\n") s!"{what}: too long, or more than a line: {message}"
    return message
  -- A platform that never had a worker: the properties are in the action's order, and a space in one is seen.
  discard <| told "a platform that nobody has" [("arch", "x86"), ("pool", "gpu ")] RPC_FAILED_PRECONDITION
    ["no worker with the platform properties \"arch\"=\"x86\", \"pool\"=\"gpu \" is there", "--platform", "exec_properties"]
  -- One that asks for machines reads of them, too.
  discard <| told "machines of a platform that nobody has" [("pool", "cluster"), ("nodes", "2")] RPC_FAILED_PRECONDITION
    ["no worker with the platform properties \"pool\"=\"cluster\" is there", "--node"]
  discard <| told "no properties, and no worker" [] RPC_FAILED_PRECONDITION ["no worker without platform properties is there", "--platform"]
  -- What is the server's to read is not a property of the platform.
  let message ← told "a platform that nobody has, with devices" [("pool", "gpu"), ("devices", "1 gpu")] RPC_FAILED_PRECONDITION
    ["\"pool\"=\"gpu\" is"]
  check (!message.contains "\"devices\"") s!"what the action asks of a worker's devices is among its platform properties: {message}"
  let long ← told "long properties" [("pool", "".pushn 'x' 5000)] RPC_FAILED_PRECONDITION ["\"pool\"=\"xxxx", "xxxx... is there"]
  check (long.length > Pool.Steps.maxShown) s!"less is repeated than may be: {long}"
  -- A worker that is there, and has less than is asked for.
  discard <| join p "a" "1 cpu"
  discard <| told "more than the worker has" [("devices", "2 gpu")] RPC_INVALID_ARGUMENT
    ["no worker without platform properties has the devices that this asks for", "--devices"]
  discard <| p.join "b".toUTF8 (Platform.keyOf #[("pool", "gpu")]) "1 cpu"
  discard <| told "more than the worker of a platform has" [("pool", "gpu"), ("devices", "2 gpu")] RPC_INVALID_ARGUMENT
    ["no worker with the platform properties \"pool\"=\"gpu\" has the devices that this asks for"]

public def main : IO UInt32 := do
  try
    goneWorkers
    limits
    words
    names
    severalMachines
    refusedWithoutMachines
    lostWorkers
    lostMachines
    sharedSetups
    readme
    IO.println "all as expected"
    -- Threads that still wait do not keep the process.
    IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
