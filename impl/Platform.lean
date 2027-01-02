module

public import impl.Affinity
public import impl.Placement
public import spec.claims.Platform.Layout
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

/-! ## Reading

A text is read in two steps, and neither calls itself without an end: first its words and signs, then what they say. What reads
items in items has a number of calls that it may make, which is more than there are words, and each call takes a word. -/

/-- A word, or a sign alone. -/
abbrev Token := String

/-- What a name is made of, and the signs, each of which is a word by itself. -/
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'
def isSign (c : Char) : Bool := c == '(' || c == ')' || c == ',' || c == '+'

def isWord (t : Token) : Bool := t.toList.all isWordChar

/-- The word that has these letters, the last first: none if there are none. -/
def wordOf (letters : List Char) : List Token := if letters.isEmpty then [] else [String.ofList letters.reverse]

/-- The words and signs in characters that come after the letters of a word that has begun. `whole` is the text, for a message. -/
def scan (whole : String) (letters : List Char) : List Char → Except String (List Token)
  | [] =>
    if letters.length > maxName then .error s!"a name of more than {maxName} characters: {Affinity.short (String.ofList letters.reverse)}"
    else .ok (wordOf letters)
  | c :: rest =>
    if isWordChar c then scan whole (c :: letters) rest
    else if letters.length > maxName then
      .error s!"a name of more than {maxName} characters: {Affinity.short (String.ofList letters.reverse)}"
    else if !isSign c && !c.isWhitespace then .error s!"'{c}' has no meaning in {Affinity.short whole}"
    else match scan whole [] rest with
      | .error e => .error e
      | .ok more => .ok (wordOf letters ++ (if isSign c then [String.singleton c] else []) ++ more)

/-- The words and signs in some text, which may not be too long. -/
def tokens (s : String) (most : Nat) : Except String (List Token) :=
  if s.utf8ByteSize > most then .error s!"more than {most} characters: {Affinity.short s}" else scan s [] s.toList

/-- Whether there are two `_` one after the other. -/
def twice : List Char → Bool
  | a :: b :: rest => a == '_' && b == '_' || twice (b :: rest)
  | _ => false

/-- Whether characters are a number as Lean's `String.toNat?` takes one: digits, between which there may be single `_`. -/
def isNumber (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all (fun c => c.isDigit || c == '_') && !twice cs && cs.head? != some '_' && cs.getLast? != some '_'

/-- The number that a word is, if it is one: what `String.toNat?` gives, which `impl.proofs.Platform` proves. -/
def number (w : Token) : Option Nat :=
  if isNumber w.toList then some ((w.toList.filter (· != '_')).foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0) else none

/-- What was read of words, and the words after it. -/
abbrev Read (α : Type) := Except String (α × List Token)

/-- The words after a sign or a word, if that is next. -/
def past (sign : Token) : List Token → Option (List Token)
  | [] => none
  | t :: rest => if t = sign then some rest else none

def word : List Token → Read String
  | [] => .error "something is missing at the end"
  | t :: rest => if !isWord t then .error s!"there should be a name before {t}" else .ok (t, rest)

/-- The most of a kind, or of groups of a type, that a number may say. -/
def maxCount : Nat := 1000000

/-- A number, or 1 if there is none, and a name. -/
def counted (ts : List Token) : Read (Nat × String) :=
  match word ts with
  | .error e => .error e
  | .ok (w, rest) => match number w with
    | none => .ok ((1, w), rest)
    | some n => if n > maxCount then .error s!"{w} is too many" else match word rest with
      | .error e => .error e
      | .ok (name, rest) => .ok ((n, name), rest)

/-- Whether a name ends in a digit. -/
def endsInDigit (name : String) : Bool := name.toList.getLast?.any Char.isDigit

/-! ## What a worker has -/

/-- An item, and the words after it. `inside` reads the items of a group. -/
def item (inside : List Token → Read (List Item)) (ts : List Token) : Read Item :=
  match counted ts with
  | .error e => .error e
  | .ok ((count, name), ts) => match past "(" ts with
    | some ts => match inside ts with
      | .error e => .error e
      | .ok (items, ts) => match past ")" ts with
        | some ts => .ok (.groups count name items, ts)
        | none => .error "a ) is missing"
    | none =>
      -- Devices get numbers after their kind, and no two may have one name then.
      if endsInDigit name then .error s!"a kind of device cannot end in a digit: {Affinity.short name}"
      else .ok (.devices count name, ts)

/-- Items, and the words after them. `calls` is how many times this may still call itself. -/
def items : Nat → List Token → Read (List Item)
  | 0, _ => .error "there are more items than words"
  | calls + 1, ts =>
    match item (items calls) ts with
    | .error e => .error e
    | .ok (first, ts) => match past "," ts with
      | some ts => match items calls ts with
        | .error e => .error e
        | .ok (rest, ts) => .ok (first :: rest, ts)
      | none => .ok ([first], ts)

/-- What some text says, if all of it is read, with as many calls as it has words and one more. -/
def read (r : Nat → List Token → Read α) (most : Nat) (s : String) : Except String α :=
  match tokens s most with
  | .error e => .error e
  | .ok ts => match r (ts.length + 1) ts with
    | .error e => .error e
    | .ok (a, []) => .ok a
    | .ok (_, t :: _) => .error s!"{t} has no meaning there in {Affinity.short s}"

mutual

/-- How many groups and devices an item is, laid out, which is known without laying it out: `impl.proofs.Platform` proves that. -/
def Item.size : Item → Nat
  | .devices n _ => n
  | .groups n _ items => n * (1 + Item.sizeAll items)

def Item.sizeAll : List Item → Nat
  | [] => 0
  | item :: rest => item.size + Item.sizeAll rest

end

def readItems (s : String) : Except String (List Item) :=
  match read items maxItems s with
  | .error e => .error e
  | .ok all => if Item.sizeAll all > maxSize then .error s!"that is more than {maxSize} groups and devices" else .ok all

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

/-- A group or a device with the number of its name. -/
def Placed.numbered (p : Placed) : StateT Names (Except String) (Placed × UInt32) := do return (p, ← Names.number p.name)

/-- The shape of groups and devices that have numbers for their names, after the whole worker. -/
def shapeWith (all : List (Placed × UInt32)) : worker_shape :=
  let groups := all.filterMap fun p => p.1.asGroup.map fun g => (p.2, g.2.toUInt32)
  let devices := all.filterMap fun p => p.1.asDevice.map fun d => (p.2, d.2.toUInt32)
  { n_groups := (groups.length + 1).toUInt32
    types := (WHOLE_WORKER :: groups.map (·.1)).toArray
    parents := (0 :: groups.map (·.2)).toArray
    n_devices := devices.length.toUInt32
    kinds := (devices.map (·.1)).toArray
    homes := (devices.map (·.2)).toArray }

/-- What a worker has, with numbers for names: those of its layout, in its order. None of something is nothing there, and takes no
name. -/
def shapeOf (all : List Item) : StateT Names (Except String) worker_shape := do
  return shapeWith (← (laid all).placed.mapM Placed.numbered)

/-- The numbers of all names in a shape. -/
def numbersOfShape (shape : worker_shape) : List UInt32 := shape.kinds.toList ++ shape.types.toList

/-- The digits of a number, as `toString` writes it, which `impl.proofs.Platform` proves: before `after`, and with more calls than
the number is. -/
def digits (calls n : Nat) (after : List Char) : List Char :=
  match calls with
  | 0 => after
  | calls + 1 => if n < 10 then Char.ofNat (48 + n) :: after else digits calls (n / 10) (Char.ofNat (48 + n % 10) :: after)

/-- The kind with a number after it. -/
def nameOf (kind : String) (n : Nat) : String := kind ++ String.ofList (digits (n + 1) n [])

/-- A name for each device of these kinds, after those of the kinds `before`: its kind, and how many of that kind came before it. -/
def namesOf (before : List String) : List String → List String
  | [] => []
  | kind :: rest => nameOf kind (before.count kind) :: namesOf (kind :: before) rest

/-- A name for each device, in the order of the layout: its kind, and a number that starts from 0 for each kind. -/
def deviceNames (all : List Item) : Array String := (namesOf [] (laid all).kinds).toArray

/-! ## What an action asks for -/

structure Part where
  demands : List (Nat × String)
  type : Option String
deriving DecidableEq

structure Asked where
  parts : List Part
  within : Option String
deriving DecidableEq

/-- What a part asks for, and the words after it. -/
def demands : Nat → List Token → Read (List (Nat × String))
  | 0, _ => .error "there are more kinds than words"
  | calls + 1, ts =>
    match counted ts with
    | .error e => .error e
    | .ok (d, ts) => match past "+" ts with
      | some ts => match demands calls ts with
        | .error e => .error e
        | .ok (rest, ts) => .ok (d :: rest, ts)
      | none => .ok ([d], ts)

/-- A part, and the words after it: what it asks for, and the type of its group if it names one. -/
def part (calls : Nat) (ts : List Token) : Read Part :=
  match demands calls ts with
  | .error e => .error e
  | .ok (demands, ts) => match past "in" ts with
    | some ts => match word ts with
      | .error e => .error e
      | .ok (type, ts) => .ok ({ demands, type := some type }, ts)
    | none => .ok ({ demands, type := none }, ts)

/-- Parts, and the words after them. -/
def parts : Nat → List Token → Read (List Part)
  | 0, _ => .error "there are more parts than words"
  | calls + 1, ts =>
    match part (calls + 1) ts with
    | .error e => .error e
    | .ok (first, ts) => match past "," ts with
      | some ts => match parts calls ts with
        | .error e => .error e
        | .ok (rest, ts) => .ok (first :: rest, ts)
      | none => .ok ([first], ts)

/-- The parts that the text of `devices` says, and the type that the text of `within` or `nodes-within` names. -/
def readParts (s : String) : Except String (List Part) := read parts maxAsked s
def readType (s : String) : Except String String := read (fun _ => word) maxAsked s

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

/-- How many devices of each kind there are in some items, by the names of the kinds. -/
def totals (all : List Item) : List (String × Nat) :=
  let kinds := (laid all).kinds
  (kinds.eraseDups.map fun kind => (kind, kinds.count kind)).mergeSort fun a b => a.1 ≤ b.1

/-- Parts that ask for so many of each kind: as many parts as it takes, but no more than `most`, as a part has only so many kinds. -/
def Asked.split (kinds : List (String × Nat)) (most : Nat) : List Part :=
  match most with
  | 0 => []
  | most + 1 =>
    if kinds.isEmpty then [] else
    { demands := (kinds.take MAX_PART_DEMANDS.toNat).map fun (kind, n) => (n, kind), type := none }
      :: split (kinds.drop MAX_PART_DEMANDS.toNat) most

/-- All devices of a machine. None if there are too many kinds for the parts of a request, or no devices. -/
def Asked.all (has : List Item) : Option Asked :=
  let kinds := totals has
  if kinds.isEmpty || kinds.length > MAX_REQUEST_PARTS.toNat * MAX_PART_DEMANDS.toNat then none
  else some { parts := Asked.split kinds MAX_REQUEST_PARTS.toNat, within := none }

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
  /-- Which actions it shares a setup with, and how it wants that used, if it says so. The properties alone do not say it: whoever has the
  action's blobs reads it (`Affinity.read`) and puts it here. -/
  said : Option Affinity.Said := none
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

/-- The digit of a number below sixteen. -/
def hexDigit (n : Nat) : Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'].getD n '*'

/-- A character as it is written between quotes: as Lean's `String.quote` writes it, of which Lean proves nothing. -/
def quotedChar (c : Char) : List Char :=
  if c = '\n' then ['\\', 'n'] else if c = '\t' then ['\\', 't'] else if c = '\\' then ['\\', '\\'] else if c = '"' then ['\\', '"']
  else if c.toNat ≤ 31 ∨ c = '\x7f' then ['\\', 'x', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- A text between quotes, and a property in a line: its name and its value in quotes, with `=` between them. -/
def quoted (s : String) : String := String.ofList ('"' :: s.toList.flatMap quotedChar ++ ['"'])
def lineOf (p : String × String) : String := quoted p.1 ++ "=" ++ quoted p.2 ++ "\n"

/-- Which worker properties these are, whatever their order: their lines, sorted. -/
def keyOf (properties : Array (String × String)) : String :=
  String.join ((properties.toList.map lineOf).mergeSort (· ≤ ·))

/-- Properties for people to read, each in a line, in their order: with its name and its value in quotes. -/
@[expose] def linesOf (properties : Array (String × String)) : List String :=
  properties.toList.map fun p => s!"{p.1.quote}={p.2.quote}"

/-- Whether an action has no more properties than it may, all of them, whatever they are for: that is what the server reads. -/
def withinLimits (properties : Array (String × String)) : Except String Unit :=
  if properties.size > maxProperties then .error s!"more than {maxProperties} platform properties"
  else if (properties.toList.map fun p => p.1.utf8ByteSize + p.2.utf8ByteSize).sum > maxPropertyBytes then
    .error s!"more than {maxPropertyBytes} bytes of platform properties"
  else .ok ()

/-- On how many machines an action runs, by what `nodes` says: a number from 1 to `maxNodes`, as Lean reads it without the blanks
around it. -/
def nodesOf (said : String) : Except String Nat :=
  match said.trimAscii.toString.toNat? with
  | some n => if n = 0 || n > maxNodes then .error s!"the property nodes is a number from 1 to {maxNodes}" else .ok n
  | none => .error s!"the property nodes is a number, and not {Affinity.short said}"

/-- What is wrong with a property, with its name before it, as Bazel's `exec_properties` have it. -/
def inProperty (name : String) (r : Except String α) : Except String α := r.mapError fun e => s!"the property {name}: {e}"

/-- The value of the property of a name, if it is there, which it may be once. -/
def valueOf (properties : Array (String × String)) (name : String) : Except String (Option String) :=
  match (properties.filter (·.1 == name)).toList with
  | [] => .ok none
  | [p] => .ok p.2
  | _ => .error s!"the property {name} is there twice"

/-- What the properties that an action is placed by say, for workers with a key. -/
def wantedOf (properties : Array (String × String)) (key : String) : Except String Wanted := do
  let one := valueOf properties
  let parts ← (← one "devices").mapM (inProperty "devices" <| readParts ·)
  let within ← (← one "within").mapM (inProperty "within" <| readType ·)
  let nodes ← (← one "nodes").mapM nodesOf
  let nodesWithin ← (← one "nodes-within").mapM (inProperty "nodes-within" <| readType ·)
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

/-- The pieces of a text between one of a character and the next: one more than it has of that character. -/
def pieces (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: rest => if c = sep then [] :: pieces sep rest else match pieces sep rest with
    | first :: more => (c :: first) :: more
    | [] => [[c]]

/-- A property: a name, which is not empty, `=` and a value. -/
def property (p : List Char) : Except String (String × String) :=
  match pieces '=' p with
  | [name, value] =>
    if name.isEmpty then .error s!"a property without a name: {String.ofList p}" else .ok (String.ofList name, String.ofList value)
  | _ => .error s!"a property is a name, = and a value: {String.ofList p}"

/-- The properties that pieces are, or what is wrong with the first that is none. -/
def properties : List (List Char) → Except String (List (String × String))
  | [] => .ok []
  | p :: more => match property p with
    | .error e => .error e
    | .ok first => match properties more with
      | .error e => .error e
      | .ok rest => .ok (first :: rest)

/-- `name=value,name=value` -/
def readProperties (s : String) : Except String (Array (String × String)) :=
  if s.isEmpty then .ok #[] else match properties (pieces ',' s.toList) with
    | .error e => .error e
    | .ok all => .ok all.toArray

end Platform
