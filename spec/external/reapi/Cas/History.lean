module

public import CStyle
public import spec.external.reapi.Cas.Server

/-! # Histories

What clients and the server did, one event after another. A rule about time takes any history, so it holds however the server came to be as
it is. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum cas_event_kind { CAS_WRITE, CAS_EVICT };

-- Something that may change a server: a client calls `Write`, or the server evicts a blob.
typedef lean struct {
  enum cas_event_kind kind;
  WriteRequest requests[];
  uint32_t n_requests;
  Digest evicted;
} cas_event;

namespace Cas

open cas_server

variable {Server : Type} [cas_server Server]

-- Lets `n` events happen to a server, in order.
void run<Server *server>(const cas_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_WRITE) {
      WriteResponse response = {};
      Write<server>(events[i].requests, events[i].n_requests, &response);
    } else if (events[i].kind == CAS_EVICT) {
      evict<server>(events[i].evicted);
    }
  }
}

-- Whether one of the events evicts `d`.
bool events_evict(const cas_event events[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_EVICT && Digest.is_same(events[i].evicted, d)) return true;
  }
  return false;
}

end Cas
