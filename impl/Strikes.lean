module

public import Init

/-! Actions under which machines went away. An action that takes down the machine that runs it would do so again each time a client
asks again, and Bazel asks again several times. So what happened is remembered for a while, by action: once `most` machines went away
while they ran it, it is not run again until `window` milliseconds have passed since the last one. Nothing here knows of threads or
of time: `impl.Pool` says when it is. -/

public section

/-- How many machines may go away under an action before it is not run any more, for how long that is remembered, in milliseconds,
and of how many actions. -/
def Strikes.most : Nat := 3
def Strikes.window : Nat := 600000
def Strikes.maxKept : Nat := 1000

structure Strikes.Entry where
  /-- Which action it is. -/
  key : ByteArray
  count : Nat
  /-- When a machine last went away under it. -/
  last : Nat
deriving DecidableEq

structure Strikes where
  /-- The newest first. -/
  entries : List Strikes.Entry := []
deriving Inhabited, DecidableEq

/-- How a run of an action ended, as far as this goes: the worker that ran it went away, as often as it is tried at all; or it was on
several machines and one went away, after it had begun there or before; or anything else. -/
inductive Strikes.Ended where
  | workerWentTooOften
  | machineWent (begun : Bool)
  | otherwise

namespace Strikes

/-- Whether what is known of an action is still to count. -/
def Entry.fresh (e : Entry) (now : Nat) : Bool := now < e.last + window

/-- So many machines went away under an action. What is too old is forgotten, and the oldest if there are too many. -/
def add (s : Strikes) (key : ByteArray) (count now : Nat) : Strikes :=
  let kept := s.entries.filter (·.fresh now)
  let before := ((kept.find? (·.key == key)).map (·.count)).getD 0
  { entries := ({ key, count := before + count, last := now } :: kept.filter (·.key != key)).take maxKept }

/-- How many machines a run counts for: all that are allowed if the worker went as often as an action is tried, since each of those
was one; one if a machine of several went once the action had begun, since it may be why; none if it had not begun. -/
def counted : Ended → Nat
  | .workerWentTooOften => most
  | .machineWent true => 1
  | _ => 0

/-- A run of an action ended. Nothing changes unless it counts. -/
def ended (s : Strikes) (key : ByteArray) (e : Ended) (now : Nat) : Strikes :=
  if counted e = 0 then s else s.add key (counted e) now

/-- Whether an action is not to run. -/
def out (s : Strikes) (key : ByteArray) (now : Nat) : Bool :=
  s.entries.any fun e => e.key == key && e.fresh now && e.count ≥ most

end Strikes
