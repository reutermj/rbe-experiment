module

public import CStyle

/-! Protobuf's words for the fields that a message is made of. Quotes are from https://protobuf.dev/programming-guides/encoding. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What kind of payload a field has, by the guide's table of wire types.
--
-- "The wire type tells the parser how big the payload after it is."
enum wire_type {
  WIRE_VARINT = 0,
  WIRE_I64 = 1,
  WIRE_LEN = 2,
  WIRE_SGROUP = 3,
  WIRE_EGROUP = 4,
  WIRE_I32 = 5
};

-- One field of a message, as it was found in some bytes. The guide calls it a record.
--
-- "each key-value pair is turned into a *record* consisting of the field number, a wire type and a payload."
typedef struct {
  uint64_t number;
  uint64_t wire_type;
  uint64_t start; -- where its payload starts in the bytes; for `WIRE_LEN`, after the length
  uint64_t size;  -- how many bytes its payload has
  uint64_t value; -- for `WIRE_VARINT`, the payload decoded; 0 for the others
} pb_field;
