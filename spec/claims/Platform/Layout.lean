module

public import Init

/-! What a worker says it has, and how that is laid out: its groups and devices one after the other, each with the group that it is in.
`impl.Platform` reads the text into items, gives the names of a layout numbers for the queue, and names the devices after it, so
that the numbers and the names are of one order. `spec.claims.Platform` says what is proved of that.

    8 cpu, 2 quad(2 pair(2 gpu))

is eight devices in the whole worker, then a `quad` in the whole worker with a `pair` in it that has two devices, and a second `pair`
with two more, then the second `quad` with the same again. The whole worker is group 0, the first `quad` group 1, its pairs 2 and 3,
the second `quad` group 4. -/

public section

namespace Platform

/-- What a worker says it has: so many devices of a kind, or so many groups of a type with these items in each. -/
inductive Item where
  | devices (count : Nat) (kind : String)
  | groups (count : Nat) (type : String) (items : List Item)

mutual

/-- Whether two items are the same, and two lists of them. -/
def Item.same : Item → Item → Bool
  | .devices n kind, .devices n' kind' => n == n' && kind == kind'
  | .groups n type items, .groups n' type' items' => n == n' && type == type' && Item.sameAll items items'
  | _, _ => false

def Item.sameAll : List Item → List Item → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Item.sameAll as bs
  | _, _ => false

end

/-- A group or a device of a worker: the name of its type or kind, and the number of the group that it is in. -/
inductive Placed where
  | group (type : String) (parent : Nat)
  | device (kind : String) (home : Nat)
deriving DecidableEq

def Placed.name : Placed → String
  | .group type _ => type
  | .device kind _ => kind

/-- The name of its type and the group that it is in, if it is a group; and the same of a device, with its kind. -/
def Placed.asGroup : Placed → Option (String × Nat)
  | .group type parent => some (type, parent)
  | .device _ _ => none

def Placed.asDevice : Placed → Option (String × Nat)
  | .group _ _ => none
  | .device kind home => some (kind, home)

structure Layout where
  /-- The groups and devices in the order in which the worker says them, a group before what is in it. -/
  placed : List Placed := []

/-- Its groups but the whole worker, in their order: group 1 is the first. Each with the name of its type and the group that it is in. -/
def Layout.groups (l : Layout) : List (String × Nat) := l.placed.filterMap (·.asGroup)

/-- The number that the next group has: as many as there are, with the whole worker, which is group 0 and not in `placed`. -/
def Layout.next (l : Layout) : Nat := l.groups.length + 1

/-- Does something so many times over. -/
def times (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (times f n a)

mutual

/-- A layout with one more item, in a group: its devices, or its groups one after the other, each with what is in it. -/
def Item.lay (parent : Nat) (l : Layout) : Item → Layout
  | .devices n kind => { l with placed := l.placed ++ List.replicate n (.device kind parent) }
  | .groups n type items =>
    times (fun l => Item.layAll l.next { placed := l.placed ++ [.group type parent] } items) n l

def Item.layAll (parent : Nat) (l : Layout) : List Item → Layout
  | [] => l
  | item :: rest => Item.layAll parent (item.lay parent l) rest

end

/-- What a worker has, laid out. -/
def laid (items : List Item) : Layout := Item.layAll 0 {} items

/-- Its devices in their order, each with the name of its kind and the group that it is in. -/
def Layout.devices (l : Layout) : List (String × Nat) := l.placed.filterMap (·.asDevice)

/-- The kinds of its devices, in their order. -/
def Layout.kinds (l : Layout) : List String := l.devices.map (·.1)

/-- The names of its types and kinds, in the order in which they come. -/
def Layout.names (l : Layout) : List String := l.placed.map (·.name)

end Platform
