module

public import CStyle
public import impl.Shards

/-! What is proved of reading an address and a port from text, as the flags `--listen`, `--workers`, `--server` and `--shards` have
them: `Shards.readAddress` and `Shards.readNames` in `impl.Shards`. `spec.claims.Listening` says which addresses are taken, in terms
of what is read here. Each property holds for every argument: any characters.

An address is four numbers with a dot between them, then a colon, then a port. A number here is written in digits, without a `0`
before it. The reader takes more than that: zeros before a number, and one `_` between two digits, as Lean's `String.toNat?` does.
What it makes of those is not said here, only that nothing else is read: so no text is an address of this machine by a property
here but one that has its four numbers, the first of them 127. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Some characters, and what is read of them: an address and a port, or nothing. Then the same for several addresses. -/
abbrev characters := List Char
abbrev address_read := Option (UInt32 × UInt16)
abbrev addresses_read := Option (List (UInt32 × UInt16))

namespace Addresses

/-! ## The words of the properties -/

/-- Whether characters are a number as people write it: digits, at least one, and no `0` before others. -/
def is_number (t : characters) : Bool := !t.isEmpty && t.all Char.isDigit && (t.length == 1 || t.head? != some '0')

/-- The number that digits stand for: each digit after ten times what is before it. Then whether that is less than a limit, and
the number as one of the four of an address, and as a port, which it fits if it is less than the limits here. -/
def number_written (t : characters) : Nat := t.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
def is_less_than (t : characters) (limit : UInt32) : Bool := number_written t < limit.toNat
def byte_of (t : characters) : UInt32 := (number_written t).toUInt32
def port_written (t : characters) : UInt16 := (number_written t).toUInt16

/-- Four numbers and a port as an address is written: `a.b.c.d:port`. -/
def address_written (a b c d port : characters) : characters := a ++ '.' :: b ++ '.' :: c ++ '.' :: d ++ ':' :: port

/-- Whether characters are digits and `_` alone, with a digit among them. -/
def is_of_digits (part : characters) : Bool := part.any Char.isDigit && part.all fun c => c.isDigit || c == '_'

/-- Whether characters have the form of an address: two parts with one colon between them, in the first of them four parts with
dots between them, and each of the five of digits. -/
def has_form_of_address (t : characters) : Bool := match t.splitOn ':' with
  | [address, port] => (address.splitOn '.').length == 4 && (port :: address.splitOn '.').all is_of_digits
  | _ => false

/-- The usual place of a server, and a place with a number that no address has. -/
def usual_place : characters := "127.0.0.1:8980".toList
def place_with_256 : characters := "256.0.0.1:80".toList

/-- Whether characters have a comma. One text with a comma and another after it. -/
def has_comma (t : characters) : Bool := t.contains ','
def with_comma (t rest : characters) : characters := t ++ ',' :: rest

/-- One address that was read as a list of one, and one before others: nothing if either is nothing. -/
def one_read (r : address_read) : addresses_read := r.map ([·])
def read_before (r : address_read) (rest : addresses_read) : addresses_read := r.bind fun first => rest.map (first :: ·)
def are_same_addresses (a b : addresses_read) : Bool := a == b

/-! ## What the properties ask of the Lean code -/

def address_in (t : characters) : address_read := Shards.readAddress (String.ofList t)
def addresses_in (t : characters) : addresses_read := Shards.readNames (String.ofList t)

def is_no_address (r : address_read) : Bool := r.isNone
def address_of (r : address_read) : UInt32 := (r.getD default).1
def port_of (r : address_read) : UInt16 := (r.getD default).2

end Addresses

open Addresses

/-! ## One address -/

-- Four numbers with dots, a colon and a port are read as that address and that port. For example, "127.0.0.1:80" is the address
-- 0x7f000001 and the port 80: the first number is the highest byte of the address. If one of the numbers is 256 or more, or the port 65536
-- or more, nothing is read.
bool prop_an_address_is_read_as_it_is_written(characters a, characters b, characters c, characters d, characters port) {
  if (!is_number(a) || !is_number(b) || !is_number(c) || !is_number(d) || !is_number(port)) return true;
  address_read r = address_in(address_written(a, b, c, d, port));
  bool fit = is_less_than(a, 256) && is_less_than(b, 256) && is_less_than(c, 256) && is_less_than(d, 256);
  if (!fit || !is_less_than(port, 65536)) return is_no_address(r);
  if (is_no_address(r) || port_of(r) != port_written(port)) return false;
  return address_of(r) == (byte_of(a) << 24 | byte_of(b) << 16 | byte_of(c) << 8 | byte_of(d));
}

-- Characters that do not have the form of an address are read as nothing.
--
-- Not covered: what the numbers are if they are not written as people write them, such as "007".
bool prop_only_what_has_the_form_is_an_address(characters t) {
  return is_no_address(address_in(t)) || has_form_of_address(t);
}

/-! ## Several -/

-- If there is no comma, a list is read as the one address that the characters are, and as nothing if they are none.
bool prop_a_list_without_a_comma_is_one_address(characters t) {
  if (has_comma(t)) return true;
  return are_same_addresses(addresses_in(t), one_read(address_in(t)));
}

-- If there is a comma, a list is read as the address before the first comma, and then those after it. If either is read as nothing, so is
-- the whole.
bool prop_a_list_with_commas_is_read_one_address_after_the_other(characters t, characters rest) {
  if (has_comma(t)) return true;
  return are_same_addresses(addresses_in(with_comma(t, rest)), read_before(address_in(t), addresses_in(rest)));
}

/-! ## Examples -/

-- The usual place of a server is the address 127.0.0.1, which is 0x7f000001, and the port 8980. With 256 for a number,
-- nothing is read.
bool witness_the_usual_place_is_read(void) {
  address_read r = address_in(usual_place);
  if (!is_no_address(address_in(place_with_256))) return false;
  return !is_no_address(r) && address_of(r) == 0x7f000001 && port_of(r) == 8980;
}
