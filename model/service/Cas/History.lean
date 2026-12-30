module

public import CStyle
public import model.service.Cas

/-! Histories of the store: what clients and the server did to it, one event after another. Properties
take an arbitrary history, so they hold in every state a store can reach. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum cas_event_kind { CAS_UPDATE, CAS_EVICT };

-- Something that changes the store: a client uploads `b` as `d`, or the server evicts `d`.
typedef lean struct {
  enum cas_event_kind kind;
  digest d;
  blob b;
} cas_event;

-- Applies `n` events to the store, in order.
void cas_run<blob_map *cas>(const cas_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_UPDATE) {
      cas_update<cas>(events[i].d, events[i].b);
    } else {
      cas_evict<cas>(events[i].d);
    }
  }
}

-- Whether one of the events is an upload or an eviction of `d`.
bool cas_events_touch(const cas_event events[], uint32_t n, digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (digest_equal(events[i].d, d)) return true;
  }
  return false;
}
