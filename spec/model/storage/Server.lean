module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History
public import spec.model.storage.History

/-! One server with a limit on its memory: the calls of `model.service`, on a store that evicts what
`spec.model.storage.Index` does. Each call says what it uses, and what the index evicts is gone for
all calls after it. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A server is three things: `ix`, which has a key for each blob in `cas` and each result in `ac`,
-- and for nothing else.

index_key blob_key(Digest d) {
  index_key key = { .is_result = false, .digest = d };
  return key;
}

index_key result_key(Digest action_digest) {
  index_key key = { .is_result = true, .digest = action_digest };
  return key;
}

-- What an entry takes besides its data. It was measured, and is no promise.
const uint64_t ENTRY_OVERHEAD = 256;

-- Keeps only what the index still has.
void server_drop_evicted<const storage_index *ix, blob_map *cas, action_map *ac>(void) {
  blob_map blobs = cas_new();
  action_map results = ac_new();
  for (uint64_t i = 0; i < ix->n; i += 1) {
    index_key key = ix->entries[i].key;
    if (key.is_result) {
      results = action_map_put(results, key.digest, action_map_get(*ac, key.digest));
    } else {
      blobs = blob_map_put(blobs, key.digest, blob_map_get(*cas, key.digest));
    }
  }
  *cas = blobs;
  *ac = results;
}

-- Something with `size` bytes was stored. False if it can never fit.
bool server_put<storage_index *ix>(index_key key, uint64_t size) {
  uint64_t bytes = size + ENTRY_OVERHEAD;
  if (bytes < size) return false; -- it overflowed
  return index_put<ix>(key, bytes);
}

-- Uses each of `n` blobs that is there.
void server_use_blobs<storage_index *ix>(const Digest digests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    index_use<ix>(blob_key(digests[i]));
  }
}

-- A client that is told a blob is there does not upload it, so that counts as a use.
export FindMissingBlobsResponse server_FindMissingBlobs<storage_index *ix, const blob_map *cas>(
    FindMissingBlobsRequest request) {
  server_use_blobs<ix>(request.blob_digests, request.n_blob_digests);
  return FindMissingBlobs<cas>(request);
}

export rpc_code server_Read<storage_index *ix, const blob_map *cas>(ReadRequest request,
    ReadResponse *response) {
  index_use<ix>(blob_key(request.resource));
  return Read<cas>(request, response);
}

export rpc_code server_Write<storage_index *ix, blob_map *cas, action_map *ac>(
    const WriteRequest requests[], uint32_t n, WriteResponse *response) {
  if (!write_names_blob(requests, n)) return RPC_INVALID_ARGUMENT;
  Digest d = requests[0].resource;
  bool there = cas_has<cas>(d);
  blob_map blobs = *cas;
  WriteResponse written = {};
  rpc_code status = Write<&blobs>(requests, n, &written);
  if (status != RPC_OK) return status;
  if (there) {
    index_use<ix>(blob_key(d));
  } else {
    if (!server_put<ix>(blob_key(d), (uint64_t)d.size_bytes)) return RPC_RESOURCE_EXHAUSTED;
    *cas = blobs;
    server_drop_evicted<ix, cas, ac>();
  }
  *response = written;
  return RPC_OK;
}

-- Uses the trees of a result, and every file in them.
void server_use_trees<storage_index *ix, const blob_map *cas>(const Digest digests[], uint32_t n) {
  server_use_blobs<ix>(digests, n);
  for (uint32_t i = 0; i < n; i += 1) {
    blob b = {};
    read_whole<cas>(digests[i], &b);
    tree_files tree = tree_of(b);
    server_use_blobs<ix>(tree.files, tree.n_files);
  }
}

-- A client that gets a result relies on all it refers to, so that all counts as used.
export rpc_code server_GetActionResult<storage_index *ix, const blob_map *cas,
    const action_map *ac>(GetActionResultRequest request, ActionResult *result) {
  ActionResult found = {};
  rpc_code status = GetActionResult<ac, cas>(request, &found);
  if (status != RPC_OK) return status;
  index_use<ix>(result_key(request.action_digest));
  if (found.has_stdout_digest) index_use<ix>(blob_key(found.stdout_digest));
  if (found.has_stderr_digest) index_use<ix>(blob_key(found.stderr_digest));
  server_use_blobs<ix>(found.output_files, found.n_output_files);
  server_use_trees<ix, cas>(found.output_directories, found.n_output_directories);
  *result = found;
  return RPC_OK;
}

-- `size` is that of the encoded result, which the model does not have.
export rpc_code server_UpdateActionResult<storage_index *ix, blob_map *cas, action_map *ac>(
    UpdateActionResultRequest request, uint64_t size, ActionResult *result) {
  if (!server_put<ix>(result_key(request.action_digest), size)) return RPC_RESOURCE_EXHAUSTED;
  rpc_code status = UpdateActionResult<ac>(request, result);
  server_drop_evicted<ix, cas, ac>();
  return status;
}
