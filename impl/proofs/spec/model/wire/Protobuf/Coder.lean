module

public import CStyle
public import spec.model.wire.Protobuf.Coder

/-! Proof helpers: the functions of our coder are those of the model. -/

@[expose] public section

variable {S : Type} [CArray S uint8_t]

@[simp] theorem our_varint_decode (c : our_coder) (data : S) (n pos value : uint64_t) :
    our_coder.varint_decode c data n pos value = Protobuf.varint_decode data n pos value := rfl
@[simp] theorem our_varint_size (c : our_coder) (value : uint64_t) : our_coder.varint_size c value = Protobuf.varint_size value := rfl
@[simp] theorem our_varint_encode (c : our_coder) (out : S) (pos value : uint64_t) :
    our_coder.varint_encode c out pos value = Protobuf.varint_encode out pos value := rfl
@[simp] theorem our_field_decode (c : our_coder) (data : S) (n pos : uint64_t) (field : pb_field) :
    our_coder.field_decode c data n pos field = Protobuf.field_decode data n pos field := rfl
