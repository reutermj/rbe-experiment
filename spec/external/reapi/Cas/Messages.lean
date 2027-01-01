module

public import CStyle
public import spec.external.grpc.Status
public import spec.external.reapi.Upload

/-! # Messages of the CAS

What a client sends to the content-addressable storage (CAS), and what it gets back. `FindMissingBlobs` is a call of REAPI's
`ContentAddressableStorage`. `Read` and `Write` are ByteStream's, and carry the blobs. What `Write` is sent is in
`spec.external.reapi.Upload`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## FindMissingBlobs -/

-- Asks which of some blobs the server does not have.
typedef lean struct {
  Digest blob_digests[];
  uint32_t n_blob_digests;
} FindMissingBlobsRequest;

typedef lean struct {
  Digest missing_blob_digests[];
  uint32_t n_missing_blob_digests;
} FindMissingBlobsResponse;

/-! ## Read -/

-- Asks for a blob, or for a part of it.
--
-- ByteStream has the name of the blob as text, `resource_name`, such as `blobs/{hash}/{size}`. Here it is the digest that the text spells.
typedef struct {
  Digest resource;
  int64_t read_offset; -- how many bytes of the blob to skip
  int64_t read_limit;  -- how many bytes to return at most, and 0 for all
} ReadRequest;

-- A server streams the data in pieces of its choice. Here it is all of them put together.
typedef lean struct {
  Blob data;
} ReadResponse;

/-! ## Write -/

typedef struct {
  int64_t committed_size; -- how many bytes of the blob the server has
} WriteResponse;
