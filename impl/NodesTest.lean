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
  let id ← modifyGet (·.arrive count within)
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
  -- More than there are in any ultraserver waits for ever, and is in nobody's way.
  let (never, now) ← arrive 5 (some "ultra")
  check now.isEmpty "five in four"
  check (!(← get).could { id := never, count := 5, within := some "ultra" }) "it could not"
  let (last, now) ← arrive 1
  check (now.map (·.1) == [last]) "it was held up by one that cannot run"
  discard <| release eight
  discard <| release never
  -- A machine that goes says whose it was.
  let [mine] := (← get).nodes.filterMap fun n => if n.gang == some last then some n.name else none
    | throw (.userError "the last one has not one machine")
  let (lost, after) := (← get).lose mine
  check (lost == some last) "the machine was the last one's"
  check (after.nodes.length == 15) "the machine that went is still there"

public def main : IO UInt32 := do
  topology.run' {}
  return 0
