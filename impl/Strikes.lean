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

structure Strikes where
  /-- The newest first. -/
  entries : List Strikes.Entry := []
deriving Inhabited

namespace Strikes

/-- Whether what is known of an action is still to count. -/
def Entry.fresh (e : Entry) (now : Nat) : Bool := now < e.last + window

/-- So many machines went away under an action. What is too old is forgotten, and the oldest if there are too many. -/
def add (s : Strikes) (key : ByteArray) (count now : Nat) : Strikes :=
  let kept := s.entries.filter (·.fresh now)
  let before := ((kept.find? (·.key == key)).map (·.count)).getD 0
  { entries := ({ key, count := before + count, last := now } :: kept.filter (·.key != key)).take maxKept }

/-- Whether an action is not to run. -/
def out (s : Strikes) (key : ByteArray) (now : Nat) : Bool :=
  s.entries.any fun e => e.key == key && e.fresh now && e.count ≥ most

end Strikes
