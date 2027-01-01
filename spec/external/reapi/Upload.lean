module

public import CStyle
public import spec.external.reapi.Digest

/-! # Uploads

A client uploads a blob with one call of `Write`, and sends it in pieces, one message for each. This says which messages are a complete
upload, and which are an upload of the whole blob.

Left out: the id of the upload, a `uuid` in the name of the blob. With it, a client can go on with an upload that broke off, in another call
that begins further on. So a call that begins at 0 is always a new upload here, and nothing is said of one that begins further on.

Left out, too: compressed uploads, which have a name of their own. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- One piece of an upload: ByteStream's `WriteRequest`.
--
-- ByteStream has the name of the blob as text, `resource_name`. Here it is the digest that the text spells.
typedef lean struct {
  bool has_resource;    -- whether this piece names the blob
  Digest resource;      -- the blob, if it does
  int64_t write_offset; -- how many bytes of the blob come before this piece
  bool finish_write;    -- whether this is the last piece
  Blob data;
} WriteRequest;

namespace Upload

/-! ## Complete uploads -/

-- An upload names its blob in the first piece.
--
-- ByteStream, of `resource_name`: "This **must** be set on the first `WriteRequest` of each `Write()` action."
bool names_blob(const WriteRequest requests[], uint32_t n) {
  return n > 0 && requests[0].has_resource;
}

-- The data of the first `n` pieces, one after the other.
Blob data(const WriteRequest requests[], uint32_t n) {
  Blob data = {};
  for (uint32_t i = 0; i < n; i += 1) {
    data = Blob.joined(data, requests[i].data);
  }
  return data;
}

/-! The next three definitions are about one piece of an upload. Pieces are numbered from 0, in the order they are sent.

For example, a client can send "hello world", which has 11 bytes, in three pieces:

    Piece   Data     Names the blob       write_offset   finish_write
    -----   ------   ------------------   ------------   ------------
    0       "hell"   yes                  0              false
    1       "o wo"   optional             4              false
    2       "rld"    optional             8              true

Piece 2 starts at 8, because "hell" and "o wo" are 8 bytes. It is the last, so it is the only one that finishes the upload. -/

-- A piece is of the same blob as piece 0. It may leave out the name, but it may not name another blob.
--
-- ByteStream, `resource_name`: "If it is set on subsequent calls, it **must** match the value of the first request."
bool names_no_other_blob(const WriteRequest requests[], uint32_t i) {
  return !requests[i].has_resource || Digest.is_same(requests[i].resource, requests[0].resource);
}

-- A piece starts where the pieces before it ended, so that nothing is missing and nothing is sent twice. Piece 0 may start anywhere.
--
-- ByteStream, `write_offset`: "this value **must** be set and **must** be equal to the sum of the first `write_offset` and the sizes of
-- all `data` bundles sent previously on this stream."
bool starts_where_others_ended(const WriteRequest requests[], uint32_t i) {
  return (uint64_t)requests[i].write_offset == (uint64_t)requests[0].write_offset + data(requests, i).size;
}

-- The last of `n` pieces says that it is the last, and no other piece does.
--
-- ByteStream, `finish_write`: "Sending any `WriteRequest`s subsequent to one in which `finish_write` is `true` will cause an error."
bool is_right_about_end(const WriteRequest requests[], uint32_t n, uint32_t i) {
  bool is_the_last = i == n - 1;
  return requests[i].finish_write == is_the_last;
}

-- An upload is complete if its first piece names a blob, and each of its pieces:
-- 1. is of that same blob,
-- 2. starts where the pieces before it ended, and
-- 3. says that it is the last if it is, and does not if it is not.
bool is_complete(const WriteRequest requests[], uint32_t n) {
  if (!names_blob(requests, n)) return false;
  for (uint32_t i = 0; i < n; i += 1) {
    if (!names_no_other_blob(requests, i)) return false;
    if (!starts_where_others_ended(requests, i)) return false;
    if (!is_right_about_end(requests, n, i)) return false;
  }
  return true;
}

-- An upload is of the whole blob if it is complete, and begins with the first byte.
--
-- ByteStream, `write_offset`: "In the first `WriteRequest` of a `Write()` action, it indicates the initial offset for the `Write()` call."
bool is_whole(const WriteRequest requests[], uint32_t n) {
  return is_complete(requests, n) && requests[0].write_offset == 0;
}

-- Whether one of the pieces finishes the upload.
bool is_finished(const WriteRequest requests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (requests[i].finish_write) return true;
  }
  return false;
}

-- Example: the pieces "a", "b" and "c" are an upload of the whole "abc". Only the first names the blob, which is how Bazel does it.
bool witness_three_pieces_are_a_whole_upload(void) {
  WriteRequest requests[3] = {};
  requests[0].has_resource = true;
  requests[0].resource.size_bytes = 3;
  requests[0].data.data = malloc(sizeof(uint8_t) * 1);
  requests[0].data.data[0] = 97;
  requests[0].data.size = 1;
  requests[1].write_offset = 1;
  requests[1].data.data = malloc(sizeof(uint8_t) * 1);
  requests[1].data.data[0] = 98;
  requests[1].data.size = 1;
  requests[2].write_offset = 2;
  requests[2].data.data = malloc(sizeof(uint8_t) * 1);
  requests[2].data.data[0] = 99;
  requests[2].data.size = 1;
  requests[2].finish_write = true;
  if (!is_whole(requests, 3)) return false;
  Blob abc = data(requests, 3);
  return abc.size == 3 && abc.data[0] == 97 && abc.data[1] == 98 && abc.data[2] == 99;
}

end Upload
