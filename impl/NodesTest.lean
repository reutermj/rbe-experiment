module

import impl.Nodes

/-! Which machines an action gets that runs on several, as a story. -/

open Nodes

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

abbrev Story := StateT State IO

def join (name : String) (location : String) : Story Unit := do
  set (← IO.ofExcept (((← get).join name (location.splitOn "/")).mapError IO.userError))

/-- An action comes. Gives its number, and who gets which machines then. -/
def arrive (count : Nat) (within : Option String := none) : Story (Nat × List (Nat × List String)) := do
  let some id ← modifyGet (·.arrive count within) | throw (.userError s!"refused: {count} machines")
  return (id, ← modifyGet (·.grant))

def release (id : Nat) : Story (List (Nat × List String)) := do
  modify (·.release id)
  modifyGet (·.grant)

/-- Two spines, each with two ultraservers of four machines. -/
def cluster : Story Unit := do
  for spine in [1, 2] do
    for ultra in [1, 2] do
      for i in [1, 2, 3, 4] do
        join s!"s{spine}u{ultra}n{i}" s!"spine{spine}/ultra{spine}{ultra}"

def topology : Story Unit := do
  cluster
  let (one, now) ← arrive 1
  check (now.length == 1) "a machine was free"
  let some (_, [single]) := now.head? | throw (.userError "not one machine")
  -- Four in one ultraserver are not those of the one that is broken already.
  let (four, now) ← arrive 4 (some "ultra")
  let some (_, names) := now.head? | throw (.userError "an ultraserver was free")
  check (names.length == 4 && !names.contains single) "not four others"
  check ((names.map (·.take 4)).eraseDups.length == 1) "not in one ultraserver"
  -- The next single machine is from the ultraserver that is broken.
  let (_, now) ← arrive 1
  let some (_, [second]) := now.head? | throw (.userError "not one machine")
  check (second.take 4 == single.take 4) "it broke another ultraserver"
  -- Eight in a spine are all of the other one.
  let (eight, now) ← arrive 8 (some "spine")
  let some (_, names) := now.head? | throw (.userError "a spine was free")
  check (names.length == 8 && (names.map (·.take 2)).eraseDups.length == 1) "not a whole spine"
  -- Nothing overtakes one that waits, though it would fit.
  let (wide, now) ← arrive 4 (some "ultra")
  check now.isEmpty "there was no whole ultraserver"
  let (small, now) ← arrive 1
  check now.isEmpty "a small one overtook"
  check ((← release one).isEmpty) "that frees no ultraserver"
  let now ← release four
  check (now.map (·.1) == [wide, small]) "both fit now"
  -- More than there are in any ultraserver is refused, and changes nothing.
  let before := (← get).waiting.length
  check ((← modifyGet (·.arrive 5 (some "ultra"))).isNone) "five in four"
  check ((← get).waiting.length == before) "one that was refused waits"
  let (last, now) ← arrive 1
  check (now.map (·.1) == [last]) "one machine was not given"
  discard <| release eight
  -- A machine that goes says whose it was.
  let [mine] := (← get).nodes.filterMap fun n => if n.gang == some last then some n.name else none
    | throw (.userError "the last one has not one machine")
  let (lost, after) := (← get).lose mine 0
  check (lost == some last) "the machine was the last one's"
  check (after.nodes.length == 15) "the machine that went is still there"

/-- With one machine there, an action for two is refused. With two, it waits, also once one of them has gone, for a second
here: then it gives up. One for a single machine does not. -/
def waiting : IO Unit := do
  let s ← IO.ofExcept ((({} : State).join "a" []).mapError IO.userError)
  check (s.arrive 2 none).1.isNone "two machines where there is one"
  let s ← IO.ofExcept ((s.join "b" []).mapError IO.userError)
  let (some held, s) := s.arrive 2 none | throw (.userError "two machines where there are two")
  let s := s.grant.2
  -- The first has both machines: the next two wait for it.
  let (some two, s) := s.arrive 2 none | throw (.userError "two machines that another has")
  let (some one, s) := s.arrive 1 none | throw (.userError "one machine that another has")
  let s := s.grant.2
  check (s.waiting.map (·.id) == [two, one]) "they do not wait for the one that has the machines"
  let (whose, s) := s.lose "b" 1000
  check (whose == some held) "the machine was the first one's"
  check (s.waiting.map (·.id) == [two, one]) "one gave up at once when a machine went"
  check (s.arrive 2 none).1.isSome "one for a machine that went a moment ago is refused"
  check (s.expire 1999 1000).1.isEmpty "one gave up before the time was over"
  let (gaveUp, s) := s.expire 2000 1000
  check (gaveUp == [two]) "the one for two machines did not give up, or the other did"
  check (s.waiting.map (·.id) == [one]) "who gave up still waits, or the other does not"
  check (s.arrive 2 none).1.isNone "one for a machine that went long ago is let in"
  -- A machine that comes back is there, and not also gone.
  let s := (s.lose "a" 3000).2
  let s ← IO.ofExcept ((s.join "a" []).mapError IO.userError)
  check (s.gone.isEmpty && s.nodes.length == 1) "a machine that came back counts twice"
  check (s.arrive 2 none).1.isNone "two machines where one came back"

/-- A machine of a pair goes and comes back in another place: it is remembered no more, and the action for the pair cannot have
its machines. The next look has it give up, and only after that look nobody has to look again. -/
def elsewhere : IO Unit := do
  let s ← IO.ofExcept ((({} : State).join "a" ["rack1"]).mapError IO.userError)
  let s ← IO.ofExcept ((s.join "b" ["rack1"]).mapError IO.userError)
  let (some pair, s) := s.arrive 2 (some "rack") | throw (.userError "two machines of a rack where there are two")
  let (_, gaveUp, s) := s.leave "b" 0
  check (gaveUp.isEmpty && !s.quiet) "one gave up at once, or nobody is to look for a machine that went"
  let s ← IO.ofExcept ((s.join "b" ["rack2"]).mapError IO.userError)
  check (s.quiet && s.waiting.map (·.id) == [pair]) "the machine that came back is remembered still, or nobody waits"
  -- Nothing is remembered, and yet one waits in vain: so it is the look that says whether anybody has to look again.
  let (gaveUp, s) := s.expire 1 1000
  check (gaveUp == [pair]) "the one for the pair did not give up at the next look"
  check (s.quiet && s.waiting.isEmpty) "somebody is to look again, or one waits in vain after the look"

/-- A machine of a pair goes, comes back, also in another place, and its worker is refused: it is remembered as it was, and the action
for the pair waits on, until the time is over that began as the machine went first. -/
def refused : IO Unit := do
  let s ← IO.ofExcept ((({} : State).join "a" ["rack1"]).mapError IO.userError)
  let s ← IO.ofExcept ((s.join "b" ["rack1"]).mapError IO.userError)
  let (some pair, s) := s.arrive 2 (some "rack") | throw (.userError "two machines of a rack where there are two")
  let s := (s.leave "b" 500).2.2
  for place in ["rack1", "rack2"] do
    let (hold, held) := s.fresh
    let held ← IO.ofExcept ((held.join "b" [place] (some hold)).mapError IO.userError)
    check held.gone.isEmpty "a machine that came back counts twice"
    let (whose, after) := held.remove "b"
    check (whose == some hold && after.nodes.map (·.name) == ["a"]) "the machine whose worker was refused is there still"
    check (after.expire 1499 1000).1.isEmpty "the one for the pair gave up as a worker was refused, before the time was over"
    check ((after.expire 1500 1000).1 == [pair]) "the one for the pair did not give up when the time was over"
  -- One that was not remembered before it came is not afterwards.
  let s ← IO.ofExcept ((s.join "c" []).mapError IO.userError)
  check ((s.remove "c").2.gone.map (·.1.name) == ["b"]) "a machine that never had a worker is remembered"

/-- As many actions wait as may, for a machine that another has. One more is refused, until one of them is done. -/
def crowded : IO Unit := do
  let mut s ← IO.ofExcept ((({} : State).join "a" []).mapError IO.userError)
  let mut last := 0
  for i in [0:maxWaiting] do
    let (some id, next) := s.arrive 1 none | throw (.userError s!"the {i}th action was refused")
    (s, last) := (next, id)
  check (s.arrive 1 none).1.isNone "more wait than may"
  check ((s.release last).arrive 1 none).1.isSome "one is refused though there is room again"

/-- No more machines that went are remembered than a platform may have. When one more goes, the one that went first is forgotten, and
an action that waited for it gives up in that step: here one for two machines of a rack, of which one went first. -/
def forgottenEarly : IO Unit := do
  let s ← IO.ofExcept ((({} : State).join "a" ["rack1"]).mapError IO.userError)
  let s ← IO.ofExcept ((s.join "b" ["rack1"]).mapError IO.userError)
  let (some two, s) := s.arrive 2 (some "rack") | throw (.userError "two machines of a rack where there are two")
  let (_, gaveUp, s) := s.leave "a" 0
  check (gaveUp.isEmpty && s.waiting.map (·.id) == [two]) "one gave up at once when a machine went"
  -- As many others go as are remembered, less one: the first is remembered still.
  let mut s := s
  for i in [0:maxNodes - 1] do
    s ← IO.ofExcept ((s.join s!"t{i}" []).mapError IO.userError)
    let (_, gaveUp, next) := s.leave s!"t{i}" 0
    check gaveUp.isEmpty s!"one gave up when the {i}th other machine went"
    s := next
  check (s.gone.length == maxNodes && s.waiting.map (·.id) == [two]) "not as many are remembered as may be, or nobody waits"
  -- One more: the first is forgotten for it, and the action cannot do without that.
  s ← IO.ofExcept ((s.join "last" []).mapError IO.userError)
  let (_, gaveUp, after) := s.leave "last" 0
  check (gaveUp == [two]) "the one whose machine was forgotten early did not give up in that step"
  check (after.waiting.isEmpty && after.gone.length == maxNodes) "who gave up still waits, or more are remembered than may be"

public def main : IO UInt32 := do
  topology.run' {}
  waiting
  elsewhere
  refused
  crowded
  forgottenEarly
  return 0
