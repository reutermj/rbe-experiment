module

public import CStyle
public import spec.model.service.ByteStream

/-! Histories of the store: what clients and the server did to it, one event after another.
Properties take an arbitrary history, so they hold in every state a store can reach. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum cas_event_kind { CAS_WRITE, CAS_EVICT };

-- Something that may change the store: a client calls `Write`, or the server evicts a blob.
typedef lean struct {
  enum cas_event_kind kind;
  WriteRequest requests[];
  uint32_t n_requests;
  Digest evicted;
} cas_event;

-- Applies `n` events to the store, in order.
void cas_run<blob_map *cas>(const cas_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_WRITE) {
      WriteResponse response = {};
      Write<cas>(events[i].requests, events[i].n_requests, &response);
    } else if (events[i].kind == CAS_EVICT) {
      cas_evict<cas>(events[i].evicted);
    }
  }
}

-- Whether one of the events evicts `d`.
bool cas_events_evict(const cas_event events[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_EVICT && digest_equal(events[i].evicted, d)) return true;
  }
  return false;
}

-- Whether `d` is one of the `n` digests.
bool digests_contain(const Digest digests[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (digest_equal(digests[i], d)) return true;
  }
  return false;
}

-- `Read` of the whole blob.
rpc_code read_whole<const blob_map *cas>(Digest d, blob *data) {
  ReadRequest request = { .resource = d };
  ReadResponse response = {};
  rpc_code status = Read<cas>(request, &response);
  *data = response.data;
  return status;
}
