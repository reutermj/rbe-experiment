module

public import impl.Affinity
public import impl.Placement
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-! What workers say they have, and what actions ask for: `devices` and `within` in Bazel's `exec_properties`. `affinity` and
`persistentWorkerKey` say which actions share a setup, which `impl.Affinity` reads. All other properties are names and values that mean
nothing to us, and an action runs on workers that have the same.

A worker has devices of some kinds, and groups of some types:

    8 cpu, 2 quad(2 pair(2 gpu))

A name with something in parentheses is a group with that in it. A number is how many there are of what follows it. The name of a kind of
device does not end in a digit.

An action asks for parts, each in one group of a type if it says so. What a part asks for is joined by `+`:

    devices = "2 gpu + 4 cpu in quad, 1 gpu", within = "board"

`within` is the type of a group that has all parts. Without `devices`, an action asks for one `cpu`. -/

public section

namespace Platform

/-- The most groups, and the most devices, that a worker may have. -/
def maxSize : Nat := 1024

/-- The most names of kinds and types on one platform. -/
def maxNames : Nat := 1000

/-- The most characters that say what an action asks for, what a worker has, and what one name is. -/
def maxAsked : Nat := 1000
def maxItems : Nat := 10000
def maxName : Nat := 100

/-- The most machines that one action may run on. -/
def maxNodes : Nat := 64

/-- The most properties, and the most bytes in all their names and values. -/
def maxProperties : Nat := 100
def maxPropertyBytes : Nat := 10000

/-! ## Reading -/

/-- A word, or a sign alone. -/
abbrev Token := String

private def isWord (t : Token) : Bool := t.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- The words and signs in some text, which may not be too long: it is read by functions that call themselves. -/
private def tokens (s : String) (most : Nat) : Except String (List Token) := do
  if s.utf8ByteSize > most then throw s!"more than {most} characters: {Affinity.short s}"
  let mut out := []
  let mut word := ""
  for c in (s.push ' ').toList do
    if isWord c.toString then word := word.push c else
    if word.length > maxName then throw s!"a name of more than {maxName} characters: {Affinity.short word}"
    if !word.isEmpty then out := word :: out
    word := ""
    if "(),+".contains c then out := c.toString :: out
    else if !c.isWhitespace then throw s!"'{c}' has no meaning in {Affinity.short s}"
  return out.reverse

private abbrev Reader := StateT (List Token) (Except String)

private def peek : Reader (Option Token) := return (← get).head?

/-- Goes past a sign, if it is next. -/
private def skip (sign : Token) : Reader Bool := do
  if (← peek) != some sign then return false
  modify List.tail
  return true

private def word : Reader String := do
  let some t := (← get).head? | throw "something is missing at the end"
  if !isWord t then throw s!"there should be a name before {t}"
  modify List.tail
  return t

/-- A number, or 1 if there is none, and a name. -/
private def counted : Reader (Nat × String) := do
  let w ← word
  match w.toNat? with
  | none => return (1, w)
  | some n => if n > 1000000 then throw s!"{w} is too many" else return (n, ← word)

private def read (r : Reader α) (most : Nat) (s : String) : Except String α := do
  let (a, rest) ← r.run (← tokens s most)
  if let some t := rest.head? then throw s!"{t} has no meaning there in {Affinity.short s}"
  return a

/-! ## What a worker has -/

inductive Item where
  | devices (count : Nat) (kind : String)
  | groups (count : Nat) (type : String) (items : List Item)

private partial def items : Reader (List Item) := do
  let (count, name) ← counted
  let item ← if ← skip "(" then
      let inner ← items
      if !(← skip ")") then throw "a ) is missing"
      pure (.groups count name inner)
    else
      -- Devices get numbers after their kind, and no two may have one name then.
      if name.back.isDigit then throw s!"a kind of device cannot end in a digit: {Affinity.short name}"
      pure (.devices count name)
  if ← skip "," then return item :: (← items) else return [item]

/-- How many groups and devices there are, together. -/
private partial def Item.size : Item → Nat
  | .devices n _ => n
  | .groups n _ items => n * (1 + (items.map size).sum)

def readItems (s : String) : Except String (List Item) := do
  let all ← read items maxItems s
  if (all.map Item.size).sum > maxSize then throw s!"that is more than {maxSize} groups and devices"
  return all

/-- Numbers for the names of kinds and types, from 1 on: 0 is the type of a whole worker. No number is used for another name, even if the
first one is forgotten. -/
structure Names where
  numbers : Std.HashMap String UInt32 := ∅
  next : Nat := 1
deriving Inhabited

def Names.number (s : String) : StateT Names (Except String) UInt32 := do
  if let some n := (← get).numbers[s]? then return n
  let n := (← get).next
  if (← get).numbers.size ≥ maxNames || n ≥ UInt32.size then throw s!"there are more than {maxNames} names of kinds and types"
  modify fun names => { numbers := names.numbers.insert s n.toUInt32, next := n + 1 }
  return n.toUInt32

/-- Forgets all names but those with these numbers. -/
def Names.only (names : Names) (used : List UInt32) : Names :=
  let used := Std.HashSet.ofList used
  { names with numbers := names.numbers.filter fun _ n => used.contains n }

/-- A shape with one more item in a group. None of something is as good as nothing, and takes no name. -/
def Item.add (parent : UInt32) (shape : worker_shape) : Item → StateT Names (Except String) worker_shape
  | .devices 0 _ => return shape
  | .groups 0 _ _ => return shape
  | .devices n kind => do
    let kind ← Names.number kind
    return { shape with
      n_devices := shape.n_devices + n.toUInt32
      kinds := shape.kinds ++ Array.replicate n kind
      homes := shape.homes ++ Array.replicate n parent }
  | .groups n type items => do
    let type ← Names.number type
    (List.range n).foldlM (init := shape) fun shape _ =>
      let group := shape.n_groups
      let shape := { shape with
        n_groups := group + 1, types := shape.types.push type, parents := shape.parents.push parent }
      items.attach.foldlM (init := shape) fun shape ⟨item, _⟩ => item.add group shape
termination_by item => sizeOf item

/-- What a worker has, with numbers for names. -/
def shapeOf (all : List Item) : StateT Names (Except String) worker_shape :=
  let empty : worker_shape :=
    { n_groups := 1, types := #[WHOLE_WORKER], parents := #[0], n_devices := 0, kinds := #[], homes := #[] }
  all.foldlM (init := empty) fun shape item => item.add 0 shape

/-- The names of kinds and types in what a worker has. -/
def Item.names : Item → List String
  | .devices n kind => if n = 0 then [] else [kind]
  | .groups n type items => if n = 0 then [] else type :: items.attach.flatMap fun ⟨item, _⟩ => item.names
termination_by item => sizeOf item

/-- The numbers of all names in a shape. -/
def numbersOfShape (shape : worker_shape) : List UInt32 := shape.kinds.toList ++ shape.types.toList

/-- A name for each device: its kind, and a number that starts from 0 for each kind. -/
partial def deviceNames (all : List Item) : Array String :=
  (all.foldl add (#[], (∅ : Std.HashMap String Nat))).1
where
  add (state : Array String × Std.HashMap String Nat) : Item → Array String × Std.HashMap String Nat
    | .devices n kind =>
      let first := state.2.getD kind 0
      (state.1 ++ (Array.range n).map (s!"{kind}{first + ·}"), state.2.insert kind (first + n))
    | .groups n _ items => (List.range n).foldl (init := state) fun state _ => items.foldl add state

/-! ## What an action asks for -/

structure Part where
  demands : List (Nat × String)
  type : Option String
deriving DecidableEq

structure Asked where
  parts : List Part
  within : Option String
deriving DecidableEq

private partial def demands : Reader (List (Nat × String)) := do
  let d ← counted
  if ← skip "+" then return d :: (← demands) else return [d]

private partial def parts : Reader (List Part) := do
  let demands ← demands
  let type ← if ← skip "in" then some <$> word else pure none
  if ← skip "," then return { demands, type } :: (← parts) else return [{ demands, type }]

def Asked.default : Asked := { parts := [{ demands := [(1, "cpu")], type := none }], within := none }

/-- The same with numbers for names. -/
def Asked.request (a : Asked) : StateT Names (Except String) device_request := do
  let type : Option String → StateT Names (Except String) UInt32
    | none => return WHOLE_WORKER
    | some t => Names.number t
  let parts ← a.parts.mapM fun p => do
    -- Nothing of a kind is as good as not to ask for it, and takes no name.
    let demands ← (p.demands.filter (·.1 != 0)).mapM fun (n, kind) => do
      let number ← Names.number kind
      return ((Inhabited.default : device_demand).modify_kind fun _ => number).modify_count fun _ => n.toUInt32
    return ({ type := ← type p.type, n_demands := demands.length.toUInt32, demands := demands.toArray } : request_part)
  return { within := ← type a.within, n_parts := parts.length.toUInt32, parts := parts.toArray }

/-- The names of kinds and types in what an action asks for. -/
def Asked.names (a : Asked) : List String :=
  a.parts.flatMap (fun p => (p.demands.filter (·.1 != 0)).map (·.2) ++ p.type.toList) ++ a.within.toList

/-- The numbers of all names in a request. -/
def numbersOfRequest (r : device_request) : List UInt32 :=
  r.within :: r.parts.toList.flatMap fun p => p.type :: p.demands.toList.map (·.kind)

/-! ## Whole machines

An action that runs on several machines has each of them to itself (`impl.Nodes`). A machine that takes part has one device more, of a kind
that is its name and `.node`, and so of no other machine. The action then asks for all the devices of each of its machines, by name, like
any other asks for some. -/

/-- The kind of the device that only the machine of a name has. -/
def nodeKind (name : String) : String := s!"{name}.node"

/-- How many devices of each kind there are in some items. -/
partial def totals (all : List Item) : List (String × Nat) :=
  (all.foldl (add 1) (∅ : Std.HashMap String Nat)).toList.mergeSort fun a b => a.1 ≤ b.1
where
  add (times : Nat) (counts : Std.HashMap String Nat) : Item → Std.HashMap String Nat
    | .devices n kind => if n * times = 0 then counts else counts.insert kind (counts.getD kind 0 + n * times)
    | .groups n _ items => items.foldl (add (n * times)) counts

/-- All devices of a machine: in as many parts as it takes, as a part has only so many kinds. None if there are too many kinds for that. -/
def Asked.all (has : List Item) : Option Asked :=
  let rec split (kinds : List (String × Nat)) (fuel : Nat) : List Part :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if kinds.isEmpty then [] else
      { demands := (kinds.take MAX_PART_DEMANDS.toNat).map fun (kind, n) => (n, kind), type := none }
        :: split (kinds.drop MAX_PART_DEMANDS.toNat) fuel
  let kinds := totals has
  if kinds.isEmpty || kinds.length > MAX_REQUEST_PARTS.toNat * MAX_PART_DEMANDS.toNat then none
  else some { parts := split kinds MAX_REQUEST_PARTS.toNat, within := none }

/-! ## Properties -/

/-- What the properties of a platform say. -/
structure Wanted where
  /-- The properties that a worker has to have, too: names and values, sorted, in one text. -/
  key : String
  asked : Asked
  /-- Whether the action says what devices it needs, and so may want to know which ones it has. -/
  says : Bool
  /-- On how many machines it runs at once, each of which it has to itself, if it says so. -/
  nodes : Option Nat := none
  /-- The type of a place that has all of these machines. -/
  nodesWithin : Option String := none
deriving DecidableEq

/-- The properties that say what an action needs of its worker's devices and machines. Then all that are for the server to read, with
those that say which actions share a setup: no worker has to have any of these. -/
def placing : List String := ["devices", "within", "nodes", "nodes-within"]
def ours : List String := placing ++ [Affinity.modeName, Affinity.keyName]

/-- The properties of an action that the server places it by, and those that a worker has to have. -/
def forPlacing (properties : Array (String × String)) : Array (String × String) := properties.filter fun p => placing.contains p.1
def forWorkers (properties : Array (String × String)) : Array (String × String) := properties.filter fun p => !ours.contains p.1

/-- Why a worker cannot have these properties, if it cannot: none of ours is a worker's to say. One that had such a property would
never have an action, as no action is for workers with it. -/
def refusedOfWorker (properties : Array (String × String)) : Option String :=
  if properties.toList.any fun p => placing.contains p.1 then some "what a worker has goes into --devices, and not into --platform"
  else if properties.toList.any fun p => ours.contains p.1 then
    some s!"{Affinity.modeName} and {Affinity.keyName} are for actions to say, and not in a worker's --platform"
  else none

/-- Which worker properties these are, whatever their order. -/
def keyOf (properties : Array (String × String)) : String :=
  let line (p : String × String) := s!"{p.1.quote}={p.2.quote}\n"
  (properties.map line |>.qsort (· < ·)).foldl (· ++ ·) ""

/-- Properties for people to read, each in a line, in their order: with its name and its value in quotes. -/
@[expose] def linesOf (properties : Array (String × String)) : List String :=
  properties.toList.map fun p => s!"{p.1.quote}={p.2.quote}"

/-- Whether an action has no more properties than it may, all of them, whatever they are for: that is what the server reads. -/
def withinLimits (properties : Array (String × String)) : Except String Unit :=
  if properties.size > maxProperties then .error s!"more than {maxProperties} platform properties"
  else if (properties.toList.map fun p => p.1.utf8ByteSize + p.2.utf8ByteSize).sum > maxPropertyBytes then
    .error s!"more than {maxPropertyBytes} bytes of platform properties"
  else .ok ()

/-- What is wrong with a property, with its name before it, as Bazel's `exec_properties` have it. -/
private def inProperty (name : String) (r : Except String α) : Except String α := r.mapError fun e => s!"the property {name}: {e}"

/-- What the properties that an action is placed by say, for workers with a key. -/
def wantedOf (properties : Array (String × String)) (key : String) : Except String Wanted := do
  let one (name : String) : Except String (Option String) :=
    match (properties.filter (·.1 == name)).toList with
    | [] => .ok none
    | [p] => .ok p.2
    | _ => .error s!"the property {name} is there twice"
  let parts ← (← one "devices").mapM (inProperty "devices" <| read parts maxAsked ·)
  let within ← (← one "within").mapM (inProperty "within" <| read word maxAsked ·)
  let nodes ← (← one "nodes").mapM fun n => match n.trimAscii.toString.toNat? with
    | some n => if n = 0 || n > maxNodes then .error s!"the property nodes is a number from 1 to {maxNodes}" else .ok n
    | none => .error s!"the property nodes is a number, and not {Affinity.short n}"
  let nodesWithin ← (← one "nodes-within").mapM (inProperty "nodes-within" <| read word maxAsked ·)
  if nodes.isNone && nodesWithin.isSome then throw "the property nodes-within goes with nodes"
  if nodes.isSome && (parts.isSome || within.isSome) then
    throw "an action has each of its nodes to itself, and so cannot say devices or within beside nodes"
  let asked := { parts := parts.getD Asked.default.parts, within }
  -- With numbers of its own for names, only for what is asked for to be looked at.
  let request ← asked.request.run' {}
  if !request_valid request then
    throw s!"the property devices is for at most {MAX_REQUEST_PARTS} parts, with at most {MAX_PART_DEMANDS} kinds in each, and none \
      is empty"
  return { asked, key, says := parts.isSome || within.isSome, nodes, nodesWithin }

/-- What the properties of an action say. Those that say which actions share a setup count towards the limits like all others, and are
not looked at otherwise: `impl.Affinity` reads them. -/
def wanted (properties : Array (String × String)) : Except String Wanted :=
  match withinLimits properties with
  | .error e => .error e
  | .ok () => wantedOf (forPlacing properties) (keyOf (forWorkers properties))

/-- `name=value,name=value` -/
def readProperties (s : String) : Except String (Array (String × String)) := do
  if s.isEmpty then return #[]
  (s.splitOn ",").toArray.mapM fun p => match p.splitOn "=" with
    | [name, value] => if name.isEmpty then throw s!"a property without a name: {p}" else return (name, value)
    | _ => throw s!"a property is a name, = and a value: {p}"

end Platform
