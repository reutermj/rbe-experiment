module

public import CStyle
public import impl.Platform
public import spec.claims.Affinity

/-! What is proved of `impl.Platform`, which reads what workers say they have and what actions ask for: what the text means, when an
action is accepted, which workers it is for, that the queue's numbers stand for what was said, that the devices have their names in
the order of the queue's numbers, and that asking for a whole machine asks for all of its devices. Each property holds for every
argument: the first lines say when it is about them.

    8 cpu, 2 quad(2 pair(2 gpu))                                what a worker has
    devices = "2 gpu + 4 cpu in quad, 1 gpu", within = "board"  what an action asks for

A text is words and signs. What they say is written here as functions that go through what is said, an item or a part at a time,
and give the words that come after it: `past_item`, `past_part` and those that they are made of. They are to be read, as are the
items themselves and how they are laid out (`spec.claims.Platform.Layout`). The properties say that the server reads a text as
something if the words say it, and else does not.

Not proved:

- That `impl.Main` and `impl.Pool` hand the text of a worker's devices to `readItems`, and refuse a worker for which it fails:
  they start workers and talk to them. `impl.PoolTest` and the tests with Bazel have workers with devices. The same of the key of
  its `--platform`, which `impl.Main` hands on when it starts, and of the queue that `impl.Pool` keeps for each key, with a lock.
  When the `--devices` and `--platform` among the program's arguments are taken is proved: `spec.claims.Listening` says it.
- That `impl.Pool` asks for an action on each of its machines with what `whole_machine` gives: it does so on threads.
  `pool-alone` in `spec/tested/Pool.md` is about that.

`spec.claims.Claims` says what the queue does with the numbers (`the_queue_has_what_they_said`), that no two names have one number
there, and when names are refused because they are too many.

The witnesses run what reads a text in Lean's kernel. They have no request and no shape: the numbers of names are kept in a hash
table, which the kernel does not run. So the example of an action that is accepted is a property, proved from the one that says
when an action is. -/

open CStyle.Ext.Api CStyle.Ext.Lean
open Affinity (most_properties most_property_bytes nothing_named)

public section

/-- A character, a number that may be any, and a number that may not be there. -/
abbrev character := Char
abbrev how_many := Nat
abbrev number_read := Option Nat

/-- The words and signs of a text: none if it is refused. -/
abbrev words_read := Option text_list

/-- What a worker says it has, what is read of a text that says so, and the parts that an action asks for, with what is read of one. -/
abbrev items_said := List Platform.Item
abbrev items_read := Except String items_said
abbrev parts_asked := List Platform.Part
abbrev parts_read := Except String parts_asked
abbrev type_read := Except String text

/-- The names that have numbers, and a shape or a request with the names after it was made: nothing if it is refused. -/
abbrev known_names := Platform.Names
abbrev shape_made := Except String (worker_shape × known_names)
abbrev request_made := Except String (device_request × known_names)

/-- All that an action asks for, a name that it may say or not, and what asks for a whole machine, if that can be asked for. -/
abbrev all_asked := Platform.Asked
abbrev name_said := Option text
abbrev whole_asked := Option Platform.Asked

/-- What the server reads of the text of `nodes`, and on how many machines an action is to run, if it says so. -/
abbrev nodes_read := Except String Nat
abbrev nodes_said := Option Nat

/-- What the server reads of the text of `--platform`. -/
abbrev properties_read := Except String names_and_values

namespace Platform

/-! ## What the properties ask of the Lean code -/

/-! ### Words -/

/-- The characters of names, the signs, and blanks: a space, a tab, or the end of a line. -/
def is_name_character (c : character) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'
def is_sign (c : character) : Bool := c == '(' || c == ')' || c == ',' || c == '+'
def is_blank (c : character) : Bool := c.isWhitespace

/-- The words of a text that may have so many bytes, as the server reads them. -/
def words_of (t : text) (most : UInt64) : words_read := (Platform.tokens t most.toNat).toOption

/-- The most characters of a name, and the most bytes of what a worker says it has and of what an action says. -/
def most_of_name : UInt64 := Platform.maxName.toUInt64
def most_for_worker : UInt64 := Platform.maxItems.toUInt64
def most_for_action : UInt64 := Platform.maxAsked.toUInt64

def has_more_bytes_than (t : text) (most : UInt64) : Bool := t.utf8ByteSize > most.toNat
def has_more_characters_than (t : text) (most : UInt64) : Bool := t.length > most.toNat
def has_no_character (t : text) : Bool := t.length == 0

/-- Whether a text has only characters of names: then it is a name, if it has one at least. -/
def is_name (t : text) : Bool := t.toList.all is_name_character

/-- A text, a character, and another text, one after the other. -/
def with_between (a : text) (c : character) (b : text) : text := a ++ String.singleton c ++ b

/-- No words, one word, and words with those that come after a sign or a blank: a sign is a word between them, a blank is not. -/
def no_words : words_read := some []
def one_word (t : text) : words_read := some [t]
def words_around (a : words_read) (c : character) (b : words_read) : words_read :=
  match a, b with
  | some a, some b => some (a ++ (if is_sign c then [String.singleton c] else []) ++ b)
  | _, _ => none

def are_refused (w : words_read) : Bool := w.isNone
def are_same_words (a b : words_read) : Bool := a == b

/-! ### What words say -/

/-- The number that a word is, as the server reads it, and as Lean's `String.toNat?` does: decimal digits, between which there may
be single `_`. -/
def number_of (word : text) : number_read := Platform.number word
def number_for_lean (word : text) : number_read := word.toNat?
def is_same_number (a b : number_read) : Bool := a == b
def is_number (read : number_read) (n : UInt32) : Bool := read == some n.toNat
def is_no_number (read : number_read) : Bool := read.isNone

/-- The most that a number may say there are of something. -/
def most_of_count : how_many := Platform.maxCount

/-- Whether a name ends in a digit. -/
def ends_in_digit (name : text) : Bool := name.toList.getLast?.any Char.isDigit

/-- The words after a word, if that is the first. -/
def past_word (word : text) (words : text_list) : Option text_list :=
  match words with
  | [] => none
  | first :: rest => if first = word then some rest else none

/-- The words after a count and a name: a number that is the count, and the name. Or the name alone, which is no number, if the
count is 1. -/
def past_counted (count : how_many) (name : text) (words : text_list) : Option text_list :=
  match words with
  | [] => none
  | first :: rest => match number_of first with
    | none => if count = 1 ∧ first = name ∧ is_name name then some rest else none
    | some n => match rest with
      | [] => none
      | second :: rest => if n = count ∧ n ≤ most_of_count ∧ second = name ∧ is_name name then some rest else none

mutual

/-- The words after those that say an item: so many devices of a kind, which does not end in a digit; or so many groups of a type,
with what is in each between parentheses. -/
def past_item : Platform.Item → text_list → Option text_list
  | .devices count kind, words => if ends_in_digit kind then none else past_counted count kind words
  | .groups count type items, words =>
    (((past_counted count type words).bind (past_word "(")).bind fun words => past_items items words).bind (past_word ")")

/-- The words after those that say items, one at least, with a comma between one and the next. -/
def past_items : items_said → text_list → Option text_list
  | [], _ => none
  | item :: more, words => match more with
    | [] => past_item item words
    | _ :: _ => ((past_item item words).bind (past_word ",")).bind fun words => past_items more words

end

/-- The words after those that say what a part asks for: so many of a kind, one at least, with a `+` between one and the next. -/
def past_demands : List (Nat × String) → text_list → Option text_list
  | [], _ => none
  | demand :: more, words => match more with
    | [] => past_counted demand.1 demand.2 words
    | _ :: _ => ((past_counted demand.1 demand.2 words).bind (past_word "+")).bind fun words => past_demands more words

/-- The words after those that say a part: what it asks for, and then `in` and the type of its group, if it names one. -/
def past_part (part : Platform.Part) (words : text_list) : Option text_list :=
  (past_demands part.demands words).bind fun words => match part.type with
    | none => some words
    | some type => (past_word "in" words).bind fun words => if is_name type then past_word type words else none

/-- The words after those that say parts, one at least, with a comma between one and the next. -/
def past_parts : parts_asked → text_list → Option text_list
  | [], _ => none
  | part :: more, words => match more with
    | [] => past_part part words
    | _ :: _ => ((past_part part words).bind (past_word ",")).bind fun words => past_parts more words

/-- Whether all the words of a text say these items, or these parts: they are the words of a text, and none is left. -/
def say_items (words : words_read) (items : items_said) : Bool := words.bind (past_items items) == some []
def say_parts (words : words_read) (parts : parts_asked) : Bool := words.bind (past_parts parts) == some []

/-- What the server reads of a text that says what a worker has, and whether that is these items. -/
def items_of (said : text) : items_read := Platform.readItems said
def are_items (read : items_read) (items : items_said) : Bool := match read with
  | .ok got => Platform.Item.sameAll got items
  | .error _ => false
def is_no_items (read : items_read) : Bool := read.toOption.isNone

/-- What the server reads of the text of `devices`, and of `within` or `nodes-within`, and whether that is these parts, or this
type. -/
def parts_of (said : text) : parts_read := Platform.readParts said
def type_of (said : text) : type_read := Platform.readType said
def are_parts (read : parts_read) (parts : parts_asked) : Bool := match read with
  | .ok got => got == parts
  | .error _ => false
def is_type (read : type_read) (type : text) : Bool := match read with
  | .ok got => got == type
  | .error _ => false

/-- The most groups and devices that a worker may have. -/
def most_groups_and_devices : how_many := Platform.maxSize
def is_at_most (a b : how_many) : Bool := a ≤ b
def is_same_count (a b : how_many) : Bool := a == b

/-- The parts that an action is taken to ask for, and the type that it is taken to name for all, if it is accepted. -/
def parts_wanted (answer : platform_answer) : parts_asked := match answer with
  | .ok wanted => wanted.asked.parts
  | .error _ => []
def within_wanted (answer : platform_answer) : name_said := match answer with
  | .ok wanted => wanted.asked.within
  | .error _ => none

/-- What the server reads of the text of `nodes`, whether that is this number, and the number that Lean's `String.toNat?` takes
the text for without the blanks around it. -/
def nodes_of (said : text) : nodes_read := Platform.nodesOf said
def is_nodes (read : nodes_read) (n : UInt32) : Bool := match read with
  | .ok got => got == n.toNat
  | .error _ => false
def number_without_blanks_for_lean (said : text) : number_read := said.trimAscii.toString.toNat?
def number_as_read (n : UInt32) : number_read := some n.toNat

/-- The most machines that an action may run on. -/
def most_nodes : UInt32 := Platform.maxNodes.toUInt32

/-- On how many machines an accepted action is to run, if it says so, and the type of a place that is to have them all. -/
def nodes_wanted (answer : platform_answer) : nodes_said := match answer with
  | .ok wanted => wanted.nodes
  | .error _ => none
def nodes_within_wanted (answer : platform_answer) : name_said := match answer with
  | .ok wanted => wanted.nodesWithin
  | .error _ => none
def is_said_nodes (read : nodes_read) (nodes : nodes_said) : Bool := match read, nodes with
  | .ok got, some n => got == n
  | _, _ => false
def says_no_nodes (nodes : nodes_said) : Bool := nodes.isNone

/-- One `cpu`, anywhere, and whether parts are the same. -/
def one_cpu_anywhere : parts_asked := [{ demands := [(1, "cpu")], type := none }]
def are_same_parts (a b : parts_asked) : Bool := a == b

/-- Whether an action that is accepted is to be told which devices it has. -/
def wants_to_know (answer : platform_answer) : Bool := match answer with
  | .ok wanted => wanted.says
  | .error _ => false

/-- Whether what is read is the type that is named, and whether none is named. -/
def is_said_type (read : type_read) (type : name_said) : Bool := match read, type with
  | .ok got, some type => got == type
  | _, _ => false
def names_no_type (type : name_said) : Bool := type.isNone

/-- The value that a property has, if it is named: that of the first, if it is named more than once. -/
def value_said (properties : names_and_values) (name : text) : name_said := (properties.toList.find? (·.1 = name)).map (·.2)

/-- Whether a text that may be there can be read, as parts, as a type, and as a number of machines: one that is not there can. -/
def reads_as_parts (said : name_said) : Bool := said.all fun said => (parts_of said).toOption.isSome
def reads_as_type (said : name_said) : Bool := said.all fun said => (type_of said).toOption.isSome
def reads_as_nodes (said : name_said) : Bool := said.all fun said => (nodes_of said).toOption.isSome

/-- The parts that an action asks for with the text of `devices`: those that it is read as, and one `cpu` anywhere without it. -/
def parts_asked_with (devices : name_said) : parts_asked := match devices with
  | none => one_cpu_anywhere
  | some said => match parts_of said with
    | .ok parts => parts
    | .error _ => []

/-- Whether parts fit a request: there are at most so many, and each asks for something, of so many kinds at most. Nothing of a
kind is as good as not to ask for it, and is no kind here. -/
def fit_request (parts : parts_asked) (most_parts most_kinds : UInt32) : Bool :=
  parts.length ≤ most_parts.toNat && parts.all fun part =>
    let kinds := part.demands.filter (·.1 != 0)
    kinds.length ≠ 0 && kinds.length ≤ most_kinds.toNat

/-! ### What a worker has, laid out -/

/-- How many groups and devices a worker has together, when it is laid out. -/
def laid_out (items : items_said) : how_many := (Platform.laid items).placed.length

/-- How many devices a worker has, and whether it has a device of a number. -/
def devices_laid (items : items_said) : how_many := (Platform.laid items).devices.length
def is_device (items : items_said) (d : UInt32) : Bool := d.toNat < (Platform.laid items).devices.length

/-- How many groups a worker has but the whole worker, and whether it has a group of a number. -/
def groups_laid (items : items_said) : how_many := (Platform.laid items).groups.length
def is_group (items : items_said) (g : UInt32) : Bool := 1 ≤ g.toNat && g.toNat ≤ (Platform.laid items).groups.length

/-- The name of the type of a group, and the number of the group that it is in. The first group that a worker says is group 1:
group 0 is the whole worker. -/
def type_of_group (items : items_said) (g : UInt32) : text := (((Platform.laid items).groups[g.toNat - 1]?).map (·.1)).getD ""
def place_of_group (items : items_said) (g : UInt32) : how_many := (((Platform.laid items).groups[g.toNat - 1]?).map (·.2)).getD 0

/-- The name of the kind of a device, and the number of the group that it is in. The first device is device 0. -/
def kind_of_device (items : items_said) (d : UInt32) : text := (((Platform.laid items).devices[d.toNat]?).map (·.1)).getD ""
def place_of_device (items : items_said) (d : UInt32) : how_many := (((Platform.laid items).devices[d.toNat]?).map (·.2)).getD 0
def is_less (a b : how_many) : Bool := a < b

/-- A count as a number of the queue's, which has 32 bits. -/
def as_number (count : how_many) : UInt32 := count.toUInt32

/-- How many devices of a kind there are, and how many of the kind of a device come before it. -/
def devices_of_kind (items : items_said) (kind : text) : how_many := (Platform.laid items).kinds.count kind
def devices_of_its_kind_before (items : items_said) (d : UInt32) : how_many :=
  ((Platform.laid items).kinds.take d.toNat).count (kind_of_device items d)

/-- Whether no kind of the devices of a worker ends in a digit. -/
def has_no_kind_ending_in_digit (items : items_said) : Bool := (Platform.laid items).kinds.all fun kind => !ends_in_digit kind

/-- How many different kinds of devices there are. -/
def kinds_said (items : items_said) : how_many := (Platform.laid items).kinds.eraseDups.length

/-! ### Numbers for names -/

/-- The shape that the server makes of what a worker has, with the names that have numbers already. -/
def shape_with (items : items_said) (names : known_names) : shape_made := Platform.shapeOf items names
def is_no_shape (made : shape_made) : Bool := made.toOption.isNone
def shape_in (made : shape_made) : worker_shape := match made with
  | .ok (shape, _) => shape
  | .error _ => { n_groups := 0, types := #[], parents := #[], n_devices := 0, kinds := #[], homes := #[] }
def names_with_shape (made : shape_made) : known_names := match made with
  | .ok (_, names) => names
  | .error _ => {}

/-- The request that the server makes of what an action asks for, with the names that have numbers already. -/
def request_with (asked : all_asked) (names : known_names) : request_made := asked.request names
def is_no_request (made : request_made) : Bool := made.toOption.isNone
def request_in (made : request_made) : device_request := match made with
  | .ok (request, _) => request
  | .error _ => { within := 0, n_parts := 0, parts := #[] }
def names_with_request (made : request_made) : known_names := match made with
  | .ok (_, names) => names
  | .error _ => {}

/-- Whether a name has this number. Then for a name that may not be said: the type of a group that is not named is the whole
worker's. -/
def is_number_of (names : known_names) (name : text) (number : UInt32) : Bool := names.numbers[name]? == some number
def is_number_of_type (names : known_names) (type : name_said) (number : UInt32) : Bool := match type with
  | none => number == WHOLE_WORKER
  | some type => is_number_of names type number

/-- What an action asks for of a part: nothing of a kind is as good as not to ask for it, and is left out. -/
def asked_of (asked : all_asked) (p : UInt32) : List (Nat × String) :=
  (((asked.parts[p.toNat]?).map (·.demands)).getD []).filter (·.1 != 0)

/-- How many parts an action asks for, the type that a part names, and the one that the action names for all. -/
def parts_said (asked : all_asked) : UInt32 := asked.parts.length.toUInt32
def type_said (asked : all_asked) (p : UInt32) : name_said := (asked.parts[p.toNat]?).bind (·.type)
def within_said (asked : all_asked) : name_said := asked.within

/-- Of how many kinds a part asks for something, and the name and the count of one of them, in their order. -/
def kinds_asked (asked : all_asked) (p : UInt32) : UInt32 := (asked_of asked p).length.toUInt32
def kind_asked (asked : all_asked) (p i : UInt32) : text := (((asked_of asked p)[i.toNat]?).map (·.2)).getD ""
def count_asked (asked : all_asked) (p i : UInt32) : how_many := (((asked_of asked p)[i.toNat]?).map (·.1)).getD 0
def is_so_many (n : UInt32) (count : how_many) : Bool := n.toNat == count

/-- Whether an action asks for no more of any kind than a number can say. -/
def counts_are_numbers (asked : all_asked) : Bool := asked.parts.all fun part => part.demands.all fun d => d.1 ≤ most_of_count

/-! ### The names of devices, and whole machines -/

/-- How many names of devices a worker is given, and the name of one. -/
def names_given (items : items_said) : how_many := (Platform.deviceNames items).size
def name_of_device (items : items_said) (d : UInt32) : text := ((Platform.deviceNames items)[d.toNat]?).getD ""

/-- A name with a number after it, as Lean writes numbers. -/
def numbered (name : text) (n : how_many) : text := name ++ toString n

/-- The kind of the device that stands for the machine of a name. -/
def kind_of_machine (name : text) : text := Platform.nodeKind name

/-- What asks for all the devices of a machine, and whether that can be asked for. -/
def whole_machine (has : items_said) : whole_asked := Platform.Asked.all has
def can_be_asked (all : whole_asked) : Bool := all.isSome

/-- How many devices of a kind are asked for, in all parts together. -/
def asked_of_kind (all : whole_asked) (kind : text) : how_many := match all with
  | some asked => ((asked.parts.flatMap (·.demands)).filter (·.2 == kind)).map (·.1) |>.sum
  | none => 0

/-- Whether nothing is said of where the devices are: no part names a type, and the action names none for all. -/
def is_anywhere (all : whole_asked) : Bool := match all with
  | some asked => asked.within.isNone && asked.parts.all (·.type.isNone)
  | none => false

/-- Whether there are at most so many parts, each of which asks for something, of so many kinds at most. -/
def has_parts_within (all : whole_asked) (parts kinds : UInt32) : Bool := match all with
  | some asked => asked.parts.length ≤ parts.toNat &&
    asked.parts.all fun part => part.demands.length ≤ kinds.toNat && part.demands.any (·.1 ≠ 0)
  | none => false

/-- Whether a worker has a device, and whether it has at most so many kinds of them. -/
def has_device (items : items_said) : Bool := (Platform.laid items).devices.length ≠ 0
def has_kinds_within (items : items_said) (most : UInt32) : Bool := kinds_said items ≤ most.toNat

/-! ### The properties of a worker -/

/-- What the server reads of the text of `--platform`, and whether that is these properties. -/
def properties_said_with (said : text) : properties_read := Platform.readProperties said
def are_properties (read : properties_read) (properties : names_and_values) : Bool := match read with
  | .ok got => got == properties
  | .error _ => false

/-- Properties as they are written: each name with `=` and its value, and a comma between one and the next. -/
def properties_as_text (properties : names_and_values) : text := ",".intercalate (properties.toList.map fun p => p.1 ++ "=" ++ p.2)

/-- Whether properties can be written so: no name is empty, and neither a name nor a value has a comma or `=`. -/
def has_no_sign (t : text) : Bool := t.toList.all fun c => c != ',' && c != '='
def can_be_written (properties : names_and_values) : Bool :=
  properties.toList.all fun p => p.1.length != 0 && has_no_sign p.1 && has_no_sign p.2

/-- Which worker properties these are, as one text: workers with the same key are in one queue. -/
def key_of (properties : names_and_values) : text := Platform.keyOf properties

/-- Whether two have the same names with the same values, each as many times: their order is nothing. -/
def are_same_in_some_order (a b : names_and_values) : Bool :=
  (a.toList ++ b.toList).all fun p => a.toList.count p == b.toList.count p

/-- The key of the workers that an accepted action is for, and the properties of an action but those that the server reads. -/
def key_wanted (answer : platform_answer) : text := match answer with
  | .ok wanted => wanted.key
  | .error _ => ""
def not_for_server (properties : names_and_values) : names_and_values := properties.filter fun p =>
  ![DEVICES_PROPERTY, WITHIN_PROPERTY, NODES_PROPERTY, NODES_WITHIN_PROPERTY, MODE_PROPERTY, KEY_PROPERTY].contains p.1

/-! ### Examples -/

def example_worker : text := "8 cpu, 2 quad(2 pair(2 gpu))"
def example_deep : items_said := [.groups 2 "a" [.devices 1 "x", .groups 2 "b" [.groups 2 "c" [.devices 1 "y"]]]]
def example_items : items_said := [.devices 8 "cpu", .groups 2 "quad" [.groups 2 "pair" [.devices 2 "gpu"]]]
def example_devices : text := "2 gpu + 4 cpu in quad, 1 gpu"
def example_parts : parts_asked :=
  [{ demands := [(2, "gpu"), (4, "cpu")], type := some "quad" }, { demands := [(1, "gpu")], type := none }]
def example_quad : text := "quad"
def example_pair : text := "pair"
def example_gpu : text := "gpu"
def example_gpu7 : text := "gpu7"
def example_x : text := "x"
def example_y7 : text := "y7"
def example_twelve : text := "12"
def example_thousand : text := "1_000"
def example_two_between : text := "1__0"
def example_one_before : text := "_1"
def example_nothing : text := ""
def example_platform : text := "pool=gpus,os=linux"
def example_properties : names_and_values := #[("pool", "gpus"), ("os", "linux")]
def example_two_signs : text := "pool=gpus=2"
def example_no_name : text := "=gpus"
def so_many (n : UInt32) : how_many := n.toNat

end Platform

open Platform

/-! ## The numbers -/

-- An action runs on 64 machines at most. A name has a hundred characters at most. What a worker says it has is ten thousand bytes at most,
-- and a thousand for what an action says with `devices`, and with `within`. A number says a million at most, and a worker has 1024 groups
-- and devices at most.
--
-- Why: our choices. A text is gone through once, and the groups and devices of a worker are gone through for each action that it might run.
bool prop_names_and_texts_have_limits(void) {
  return most_of_name == 100 && most_for_worker == 10000 && most_for_action == 1000
      && is_same_count(most_of_count, so_many(1000000)) && is_same_count(most_groups_and_devices, so_many(1024))
      && most_nodes == 64;
}

/-! ## Words -/

-- A text of more bytes than it may have is refused.
bool prop_a_text_that_is_too_long_is_refused(text t, uint64_t most) {
  if (!has_more_bytes_than(t, most)) return true;
  return are_refused(words_of(t, most));
}

-- A text of nothing but the characters of names is one word, itself, if it has a hundred characters at most, and is refused if it
-- has more. Without a character, it is no words.
bool prop_a_name_is_one_word(text t, uint64_t most) {
  if (has_more_bytes_than(t, most) || !is_name(t)) return true;
  if (has_no_character(t)) return are_same_words(words_of(t, most), no_words);
  if (has_more_characters_than(t, most_of_name)) return are_refused(words_of(t, most));
  return are_same_words(words_of(t, most), one_word(t));
}

-- A blank or a sign ends the word before it, and a sign is a word by itself. So the words of a text with one of them in it are the words
-- before it, the sign if it is one, and the words after it. If what is before or after it is refused, so is the whole.
--
-- For example, `2 pair(4 cpu)` has the words `2`, `pair`, `(`, `4`, `cpu` and `)`.
bool prop_blanks_and_signs_are_between_words(text a, character c, text b, uint64_t most) {
  text whole = with_between(a, c, b);
  if (has_more_bytes_than(whole, most) || (!is_blank(c) && !is_sign(c))) return true;
  return are_same_words(words_of(whole, most), words_around(words_of(a, most), c, words_of(b, most)));
}

-- A text with any other character is refused.
bool prop_a_text_with_another_character_is_refused(text a, character c, text b, uint64_t most) {
  if (is_name_character(c) || is_blank(c) || is_sign(c)) return true;
  return are_refused(words_of(with_between(a, c, b), most));
}

-- No sign and no blank is a character of names.
--
-- Why: so a character between words is never one of a word too, and the properties above are about different texts.
bool prop_signs_and_blanks_are_not_of_names(character c) {
  if (!is_blank(c) && !is_sign(c)) return true;
  return !is_name_character(c);
}

bool witness_the_words_of_the_example_say_it(void) {
  return say_items(words_of(example_worker, most_for_worker), example_items);
}

/-! ## What the words say -/

-- If Lean takes a word for a number, the word is read as that number. Any other word is read as none.
--
-- Why: our choice. So `1_000` is a thousand, as in Lean.
bool prop_a_number_is_what_lean_takes_for_one(text word) {
  return is_same_number(number_of(word), number_for_lean(word));
}

bool witness_numbers_are_digits_with_single_underscores(void) {
  return is_number(number_of(example_twelve), 12) && is_number(number_of(example_thousand), 1000)
      && is_no_number(number_of(example_two_between)) && is_no_number(number_of(example_one_before))
      && is_no_number(number_of(example_nothing)) && is_no_number(number_of(example_gpu7));
}

-- What a worker says it has is read as some items if its words say these items and no more, and the items are 1024 groups and devices at
-- most when they are laid out. If not, it is not read as these.
--
-- Why: `items` is any. So a text is read as one thing at most, and a text that says nothing of the kind is refused.
bool prop_what_a_worker_has_is_read_as_it_is_said(text said, items_said items) {
  bool says = say_items(words_of(said, most_for_worker), items);
  return are_items(items_of(said), items) == (says && is_at_most(laid_out(items), most_groups_and_devices));
}

bool witness_the_example_of_a_worker_is_read(void) {
  return are_items(items_of(example_worker), example_items);
}

-- A kind of device that ends in a digit is refused: the names of devices would not tell two kinds apart.
bool witness_a_kind_that_ends_in_a_digit_is_refused(void) {
  return is_no_items(items_of(example_gpu7)) && !is_no_items(items_of(example_gpu));
}

-- When it is laid out, each group is in one that comes before it, and each device is in a group that there is, which may be the whole
-- worker. `g` is any group and `d` any device.
--
-- Why: so whoever goes from a device to the group that it is in, and on to the one that that is in, comes to the whole worker.
bool prop_what_is_laid_out_is_in_groups_before_it(items_said items, uint32_t g, uint32_t d) {
  if (is_group(items, g) && !is_less(place_of_group(items, g), so_many(g))) return false;
  if (is_device(items, d) && !is_at_most(place_of_device(items, d), groups_laid(items))) return false;
  return true;
}

-- What an action says with `devices` is read as some parts if its words say these parts and no more. If not, it is not read as these.
bool prop_what_an_action_asks_for_is_read_as_it_is_said(text said, parts_asked parts) {
  return are_parts(parts_of(said), parts) == say_parts(words_of(said, most_for_action), parts);
}

bool witness_the_example_of_an_action_is_read(void) {
  return are_parts(parts_of(example_devices), example_parts);
}

-- What an action says with `within`, or with `nodes-within`, is read as a type if it is that one word, and the word is a name. If not, it
-- is not read as that type.
bool prop_a_type_is_one_name(text said, text type) {
  return is_type(type_of(said), type) == (are_same_words(words_of(said, most_for_action), one_word(type)) && is_name(type));
}

bool witness_a_type_is_read(void) {
  return is_type(type_of(example_quad), example_quad) && !is_type(type_of(example_devices), example_quad);
}

/-! ## What an action says -/

namespace Platform

-- Whether an action says one of `devices`, `within`, `nodes` and `nodes-within` more than once.
bool says_one_twice(names_and_values properties) {
  return Affinity.is_named_twice(properties, DEVICES_PROPERTY) || Affinity.is_named_twice(properties, WITHIN_PROPERTY)
      || Affinity.is_named_twice(properties, NODES_PROPERTY) || Affinity.is_named_twice(properties, NODES_WITHIN_PROPERTY);
}

-- Whether each of the four that an action says can be read.
bool can_read_each(names_and_values properties) {
  return reads_as_parts(value_said(properties, DEVICES_PROPERTY)) && reads_as_type(value_said(properties, WITHIN_PROPERTY))
      && reads_as_nodes(value_said(properties, NODES_PROPERTY)) && reads_as_type(value_said(properties, NODES_WITHIN_PROPERTY));
}

-- Whether those of the four that an action says go together: an action with `nodes` says neither `devices` nor `within`, as it has each of
-- its machines to itself, and one without `nodes` does not say `nodes-within`.
bool go_together(names_and_values properties) {
  if (Affinity.is_named(properties, NODES_PROPERTY)) {
    return !Affinity.is_named(properties, DEVICES_PROPERTY) && !Affinity.is_named(properties, WITHIN_PROPERTY);
  }
  return !Affinity.is_named(properties, NODES_WITHIN_PROPERTY);
}

-- Whether what an action asks for with `devices` fits a request: 8 parts at most, each of which asks for something, of 16 kinds at most.
bool asks_for_what_fits(names_and_values properties) {
  return fit_request(parts_asked_with(value_said(properties, DEVICES_PROPERTY)), MAX_REQUEST_PARTS, MAX_PART_DEMANDS);
}

end Platform

-- An action is accepted if all of this is so, and refused if not:
-- 1. It has few properties: a hundred at most, in ten thousand bytes.
-- 2. It says none of `devices`, `within`, `nodes` and `nodes-within` twice.
-- 3. Each of them that it says can be read.
-- 4. Those that it says go together.
-- 5. What it asks for fits a request.
bool prop_an_action_is_accepted_if_what_it_says_can_be_read(names_and_values properties) {
  return Affinity.is_accepted(Affinity.platform_of(properties))
      == (Affinity.are_few(properties, most_properties, most_property_bytes) && !says_one_twice(properties) && can_read_each(properties)
          && go_together(properties) && asks_for_what_fits(properties));
}

-- An action with the example of `devices`, within a `quad`, is accepted, and it is not if it says `devices` twice.
--
-- Why: it follows from the property above, and shows an action that it accepts. It is no witness, as what is asked for gets numbers from a
-- hash table, which Lean's kernel does not run.
bool prop_the_example_of_an_action_is_accepted(void) {
  names_and_values example = Affinity.and_named(Affinity.named(DEVICES_PROPERTY, example_devices), WITHIN_PROPERTY, example_quad);
  return Affinity.is_accepted(Affinity.platform_of(example)) && !Affinity.is_accepted(Affinity.platform_of(Affinity.and_named(example,
      DEVICES_PROPERTY, example_devices)));
}

-- An action that is accepted asks for the parts that the text of its `devices` is read as. If it has no `devices`, it asks for one `cpu`
-- anywhere. `said` is any text.
bool prop_an_action_asks_for_what_devices_says(names_and_values properties, text said) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  if (!Affinity.is_named(properties, DEVICES_PROPERTY)) return are_same_parts(parts_wanted(answer), one_cpu_anywhere);
  if (!Affinity.is_named_with(properties, DEVICES_PROPERTY, said)) return true;
  return are_parts(parts_of(said), parts_wanted(answer));
}

-- An action that is accepted names, for all its parts, the type that the text of its `within` is read as. If it has no `within`, it names
-- none.
bool prop_an_action_names_the_type_that_within_says(names_and_values properties, text said) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  if (!Affinity.is_named(properties, WITHIN_PROPERTY)) return names_no_type(within_wanted(answer));
  if (!Affinity.is_named_with(properties, WITHIN_PROPERTY, said)) return true;
  return is_said_type(type_of(said), within_wanted(answer));
}

-- An action that is accepted is to be told which devices it has if it says `devices` or `within`, and not if it says neither.
bool prop_an_action_is_told_its_devices_if_it_says_which(names_and_values properties) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  return wants_to_know(answer) == (Affinity.is_named(properties, DEVICES_PROPERTY) || Affinity.is_named(properties, WITHIN_PROPERTY));
}

-- What an action says with `nodes` is read as a number of machines if Lean takes the text, without the blanks around it, for that number,
-- and the number is from 1 to 64. If not, it is not read as that number. `n` is any number.
bool prop_nodes_is_a_number_from_1_to_64(text said, uint32_t n) {
  bool reads = is_same_number(number_without_blanks_for_lean(said), number_as_read(n));
  return is_nodes(nodes_of(said), n) == (reads && n >= 1 && n <= most_nodes);
}

-- An action that is accepted runs on as many machines as the text of its `nodes` is read as. If it has no `nodes`, it runs on one worker,
-- as any other.
bool prop_an_action_has_as_many_machines_as_nodes_says(names_and_values properties, text said) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  if (!Affinity.is_named(properties, NODES_PROPERTY)) return says_no_nodes(nodes_wanted(answer));
  if (!Affinity.is_named_with(properties, NODES_PROPERTY, said)) return true;
  return is_said_nodes(nodes_of(said), nodes_wanted(answer));
}

-- The place that is to have all its machines is of the type that the text of its `nodes-within` is read as. If it has no `nodes-within`,
-- they may be anywhere.
bool prop_an_action_has_its_machines_where_nodes_within_says(names_and_values properties, text said) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  if (!Affinity.is_named(properties, NODES_WITHIN_PROPERTY)) return names_no_type(nodes_within_wanted(answer));
  if (!Affinity.is_named_with(properties, NODES_WITHIN_PROPERTY, said)) return true;
  return is_said_type(type_of(said), nodes_within_wanted(answer));
}

/-! ## The properties of a worker -/

-- What a worker says with `--platform` is read as some properties if it is these as they are written, and they can be written. If not, it
-- is not read as these, so a text is read as one thing at most.
--
-- They are written with `=` between a name and its value, and a comma between one property and the next. They can be written if no name is
-- empty, and neither a name nor a value has a comma or `=`.
bool prop_the_properties_of_a_worker_are_read_as_they_are_written(text said, names_and_values properties) {
  return are_properties(properties_said_with(said), properties)
      == (Affinity.is_same_text(said, properties_as_text(properties)) && can_be_written(properties));
}

bool witness_the_example_of_properties_is_read(void) {
  return are_properties(properties_said_with(example_platform), example_properties)
      && are_properties(properties_said_with(example_nothing), nothing_named)
      && !are_properties(properties_said_with(example_two_signs), nothing_named)
      && !are_properties(properties_said_with(example_no_name), Affinity.named(example_nothing, example_gpu));
}

-- If two workers have the same properties, in any order, they have one key. If they do not, they have two.
--
-- Why: workers with one key are in one queue, and run the same actions.
bool prop_one_key_is_the_same_properties_in_some_order(names_and_values a, names_and_values b) {
  return Affinity.is_same_text(key_of(a), key_of(b)) == are_same_in_some_order(a, b);
}

-- An action that is accepted is for the workers that have its properties, in any order: all of them but those that the server reads itself,
-- as `devices`, and no others.
--
-- Why: our choice. A worker has what it says with `--platform`, and it does not say what the server reads of an action.
bool prop_an_action_is_for_the_workers_with_its_other_properties(names_and_values properties) {
  platform_answer answer = Affinity.platform_of(properties);
  if (!Affinity.is_accepted(answer)) return true;
  return Affinity.is_same_text(key_wanted(answer), key_of(not_for_server(properties)));
}

/-! ## The numbers of the queue -/

-- The shape that is made of what a worker has has as many groups and devices as are laid out, and one group more: the whole worker, which
-- is group 0 and has no group around it.
--
-- Why: the queue reads shapes, in which each name of a type or a kind is a number. This property and the two after it say that the shape is
-- the layout with numbers for names, in the same order.
bool prop_a_shape_has_as_many_groups_and_devices_as_said(items_said items, known_names names) {
  shape_made made = shape_with(items, names);
  if (is_no_shape(made)) return true;
  worker_shape shape = shape_in(made);
  if (shape.n_groups != 1 + as_number(groups_laid(items)) || shape.n_devices != as_number(devices_laid(items))) return false;
  return shape.types[0] == WHOLE_WORKER && shape.parents[0] == 0;
}

-- Each other group of the shape has the number of the name of its type, as the names have it afterwards, and is in the group that the
-- layout says. `g` is any group.
bool prop_a_shape_has_the_groups_said(items_said items, known_names names, uint32_t g) {
  shape_made made = shape_with(items, names);
  if (is_no_shape(made)) return true;
  worker_shape shape = shape_in(made);
  if (g < 1 || g >= shape.n_groups) return true;
  return is_number_of(names_with_shape(made), type_of_group(items, g), shape.types[g])
      && shape.parents[g] == as_number(place_of_group(items, g));
}

-- Each device of the shape has the number of its kind, as the names have it afterwards, and is in the group that the layout says. `d` is
-- any device.
bool prop_a_shape_has_the_devices_said(items_said items, known_names names, uint32_t d) {
  shape_made made = shape_with(items, names);
  if (is_no_shape(made)) return true;
  worker_shape shape = shape_in(made);
  if (d >= shape.n_devices) return true;
  return is_number_of(names_with_shape(made), kind_of_device(items, d), shape.kinds[d])
      && shape.homes[d] == as_number(place_of_device(items, d));
}

-- The request that is made of what an action asks for has as many parts, and the number of the type that the action names for all of them.
-- If the action names none, that is the whole worker's.
--
-- Why: the queue reads requests, in which each name of a type or a kind is a number. This property and the two after it say that the
-- request is what was asked with numbers for names, in the same order.
--
-- Not covered: an action that asks for more of a kind than a number can say. No text says one, and a machine has 1024 devices at most.
bool prop_a_request_has_as_many_parts_as_asked(all_asked asked, known_names names) {
  request_made made = request_with(asked, names);
  if (is_no_request(made) || !counts_are_numbers(asked)) return true;
  device_request request = request_in(made);
  return request.n_parts == parts_said(asked) && is_number_of_type(names_with_request(made), within_said(asked), request.within);
}

-- Each part has the number of the type that it names, and asks for as many kinds as were asked for. If it names none, its type is the whole
-- worker's. `p` is any part.
bool prop_a_request_has_the_parts_asked(all_asked asked, known_names names, uint32_t p) {
  request_made made = request_with(asked, names);
  if (is_no_request(made) || !counts_are_numbers(asked)) return true;
  device_request request = request_in(made);
  if (p >= request.n_parts) return true;
  return is_number_of_type(names_with_request(made), type_said(asked, p), request.parts[p].type)
      && request.parts[p].n_demands == kinds_asked(asked, p);
}

-- For each kind of which a part asks for something, it has the number of that kind, and how many. `p` is any part and `i` any kind that it
-- asks for.
bool prop_a_request_has_the_kinds_asked(all_asked asked, known_names names, uint32_t p, uint32_t i) {
  request_made made = request_with(asked, names);
  if (is_no_request(made) || !counts_are_numbers(asked)) return true;
  device_request request = request_in(made);
  if (p >= request.n_parts || i >= request.parts[p].n_demands) return true;
  return is_number_of(names_with_request(made), kind_asked(asked, p, i), request.parts[p].demands[i].kind)
      && is_so_many(request.parts[p].demands[i].count, count_asked(asked, p, i));
}

/-! ## The names of devices -/

-- A worker is given a name for each of its devices, in the order of the layout, which is that of the numbers above. The name is that of the
-- kind of the device, and after it how many devices of that kind come before it. So the first `gpu` is `gpu0`.
bool prop_a_device_is_named_by_its_kind_and_its_place(items_said items, uint32_t d) {
  if (!is_same_count(names_given(items), devices_laid(items))) return false;
  if (!is_device(items, d)) return true;
  return Affinity.is_same_text(name_of_device(items, d), numbered(kind_of_device(items, d), devices_of_its_kind_before(items, d)));
}

-- No two devices of a worker have one name, if none of their kinds ends in a digit. `d` and `e` are any two devices.
--
-- Why: an action is told its devices by these names. With a kind that ends in a digit, the number after it could not be told from the kind.
bool prop_no_two_devices_have_one_name(items_said items, uint32_t d, uint32_t e) {
  if (!has_no_kind_ending_in_digit(items) || !is_device(items, d) || !is_device(items, e) || d == e) return true;
  return !Affinity.is_same_text(name_of_device(items, d), name_of_device(items, e));
}

-- No kind of the devices of what is read ends in a digit.
--
-- Why: so by the property above, no two devices of a worker that is read have one name.
bool prop_no_kind_that_is_read_ends_in_a_digit(text said, items_said items) {
  if (!are_items(items_of(said), items)) return true;
  return has_no_kind_ending_in_digit(items);
}

bool witness_the_last_gpu_of_the_example_is_gpu7(void) {
  return is_same_count(devices_laid(example_items), so_many(16)) && is_same_count(groups_laid(example_items), so_many(6))
      && Affinity.is_same_text(name_of_device(example_items, 15), example_gpu7) && Affinity.is_same_text(type_of_group(example_items, 6),
          example_pair)
      && is_same_count(place_of_group(example_items, 6), so_many(4)) && is_same_count(place_of_device(example_items, 15), so_many(6));
}

-- Three groups deep: the second `a` is group 8, its second `b` group 12, and the last `c`, group 14, is in that and has the last
-- of ten devices, `y7`. The second `x` is device 5, in group 8.
bool witness_groups_in_groups_in_groups_are_laid_out(void) {
  return is_same_count(devices_laid(example_deep), so_many(10)) && is_same_count(groups_laid(example_deep), so_many(14))
      && is_same_count(place_of_group(example_deep, 8), so_many(0)) && is_same_count(place_of_group(example_deep, 12), so_many(8))
      && is_same_count(place_of_group(example_deep, 14), so_many(12)) && is_same_count(place_of_device(example_deep, 9), so_many(14))
      && is_same_count(place_of_device(example_deep, 5), so_many(8)) && Affinity.is_same_text(kind_of_device(example_deep, 5), example_x)
      && Affinity.is_same_text(name_of_device(example_deep, 9), example_y7);
}

/-! ## A whole machine -/

-- A machine that takes part in actions on several has a device that stands for it, of a kind that is of this machine alone: machines with
-- different names have different kinds, and with one name, one.
bool prop_the_kind_of_a_machine_is_of_no_other(text a, text b) {
  return Affinity.is_same_text(kind_of_machine(a), kind_of_machine(b)) == Affinity.is_same_text(a, b);
}

-- All devices of a machine can be asked for if it has one, and has no more kinds of them than a request has room for. If not, they cannot.
bool prop_a_whole_machine_can_be_asked_for_with_few_kinds(items_said has) {
  return can_be_asked(whole_machine(has)) == (has_device(has) && has_kinds_within(has, MAX_REQUEST_PARTS * MAX_PART_DEMANDS));
}

-- What asks for a whole machine asks for as many devices of each kind as the machine has, anywhere on it, in parts that a request has room
-- for. `kind` is any name.
--
-- Why: an action that has all of a machine's devices has the machine to itself.
bool prop_a_whole_machine_is_all_of_its_devices(items_said has, text kind) {
  whole_asked all = whole_machine(has);
  if (!can_be_asked(all)) return true;
  if (!is_same_count(asked_of_kind(all, kind), devices_of_kind(has, kind))) return false;
  return is_anywhere(all) && has_parts_within(all, MAX_REQUEST_PARTS, MAX_PART_DEMANDS);
}
