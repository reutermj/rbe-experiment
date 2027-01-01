module

public import CStyle
public import spec.external.reapi.ActionCache.Messages

/-! # What an action cache is

It maps actions to their results, and the results refer to blobs of the CAS. So a server with an action cache has a CAS, too. The rules for
it are in `spec.external.reapi.ActionCache`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A server with a CAS and an action cache is anything that has the five of `cas_server` and these three. They are written as there.

- `evict_result` is not a call. A server may drop any result at any time, and this is how it is after that.
- The others are the calls that clients make. `GetActionResult` changes nothing that a client can see. -/
class action_cache_server (Server : Type) extends cas_server Server where
  evict_result : Server → Digest → void × Server
  GetActionResult : Server → GetActionResultRequest → ActionResult → rpc_code × ActionResult
  UpdateActionResult : Server → UpdateActionResultRequest → ActionResult → rpc_code × Server × ActionResult

/-! So that C can call them, as in `spec.external.reapi.Cas.Server`. -/

@[expose] def action_cache_server.evict_result.cModelParams := "1"
@[expose] def action_cache_server.evict_result.cRefs := "0"
@[expose] def action_cache_server.GetActionResult.cModelParams := "1"
@[expose] def action_cache_server.GetActionResult.cRefs := "2"
@[expose] def action_cache_server.UpdateActionResult.cModelParams := "1"
@[expose] def action_cache_server.UpdateActionResult.cRefs := "0,2"
