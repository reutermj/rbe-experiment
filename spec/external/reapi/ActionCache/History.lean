module

public import CStyle
public import spec.external.reapi.ActionCache.Server

/-! # Histories of a server with an action cache

As in `spec.external.reapi.Cas.History`, with what may change the results. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum action_cache_event_kind { ACTION_CACHE_WRITE, ACTION_CACHE_EVICT_BLOB, ACTION_CACHE_UPDATE_RESULT, ACTION_CACHE_EVICT_RESULT };

-- Something that may change a server: a client uploads a blob or a result, or the server evicts one.
typedef lean struct {
  enum action_cache_event_kind kind;
  WriteRequest writes[];
  uint32_t n_writes;
  Digest evicted;              -- the digest of the blob, or of the action whose result it is
  UpdateActionResultRequest update;
} action_cache_event;

namespace ActionCache

open cas_server action_cache_server

variable {Server : Type} [action_cache_server Server]

-- Lets one event happen to a server.
void happen<Server *server>(const action_cache_event event) {
  if (event.kind == ACTION_CACHE_WRITE) {
    WriteResponse response = {};
    Write<server>(event.writes, event.n_writes, &response);
  } else if (event.kind == ACTION_CACHE_EVICT_BLOB) {
    evict<server>(event.evicted);
  } else if (event.kind == ACTION_CACHE_UPDATE_RESULT) {
    ActionResult uploaded = {};
    UpdateActionResult<server>(event.update, &uploaded);
  } else if (event.kind == ACTION_CACHE_EVICT_RESULT) {
    evict_result<server>(event.evicted);
  }
}

-- Lets `n` events happen to a server, in order.
void run<Server *server>(const action_cache_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    happen<server>(events[i]);
  }
}

end ActionCache
