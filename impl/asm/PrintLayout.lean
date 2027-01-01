module

public import spec.assumptions.LeanObject

/-! Writes C to the file it is given: static assertions that `lean.h` has the numbers of `spec.assumptions.LeanObject`, so that it does not
compile if `lean.h` has others. Nothing of it is in the program. -/

open LeanObject

public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: print_layout FILE"; return 1
  let field (type name : String) (offset size : Nat) :=
    s!"_Static_assert(offsetof({type}, {name}) == {offset} && sizeof((({type} *)0)->{name}) == {size}, \"{type}.{name}\");"
  let lines := ["#include <lean/lean.h>", "#include <stddef.h>",
    field "lean_object" "m_rc" rcOffset 4,
    "_Static_assert(offsetof(lean_sarray_object, m_header) == 0, \"lean_sarray_object.m_header\");",
    field "lean_sarray_object" "m_size" sizeOffset 8,
    field "lean_sarray_object" "m_data[0]" dataOffset 1]
  IO.FS.writeFile path ("\n".intercalate lines ++ "\n")
  return 0
