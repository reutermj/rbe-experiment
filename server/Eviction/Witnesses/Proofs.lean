module

public import CStyle
public import server.Eviction

/-! The witnesses of `server.Eviction`. They run the model, which takes long: here, nothing else waits for that. -/

open CStyle.Ext.Api

public section

#witness witness_the_least_recently_used_is_evicted
#witness witness_the_latest_used_stay
#witness witness_replacing_evicts_no_latest
