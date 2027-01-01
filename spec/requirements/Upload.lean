module

public import CStyle
public import spec.external.reapi.Upload

/-! # Good uploads

Which uploads our server promises to take. `spec.external.reapi.Upload` says what an upload is, and when it is one of the whole blob. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Upload

-- A blob is within a size limit if it is no larger. A limit of 0 means that there is none.
--
-- REAPI, of `max_cas_blob_size_bytes`: "If it is 0, it means there is no limit set."
bool is_within_limit(Digest d, int64_t size_limit) {
  return size_limit == 0 || d.size_bytes <= size_limit;
}

-- A good upload is complete and begins with the first byte of the blob, its data matches the digest that it names, and the blob is within
-- the server's size limit.
--
-- Why it has to begin with the first byte: our choice. ByteStream lets a client go on with an upload that broke off, and we do not support
-- that: a client sends the blob again.
--
-- The word is ours: REAPI has no name for this.
bool is_good(const WriteRequest requests[], uint32_t n, int64_t size_limit) {
  Digest d = requests[0].resource;
  return is_whole(requests, n)
      && Digest.is_of(d, data(requests, n))
      && is_within_limit(d, size_limit);
}

end Upload
