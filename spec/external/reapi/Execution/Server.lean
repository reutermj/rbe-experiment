module

public import CStyle
public import spec.external.reapi.Execution.Messages
public import spec.external.reapi.ActionCache.Server

/-! # What a server that runs actions is

It has a CAS, which its clients upload actions to, and an action cache, which it puts results into. The rules for it are in
`spec.external.reapi.Execution`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A server that runs actions is anything that has the eight of `action_cache_server` and these two.

- `max_timeout_seconds` is not a call. It is the longest that the server lets a command run, and the server's choice.
- `Execute` is the call that clients make, from the request to the last answer. Two things in it are not said between client and server:
  - The outcome goes in: what comes of the command if it runs. The server does not choose it, and neither do the rules.
  - A `Bool` comes out: whether the command ran for this answer, and was not only looked up or refused. No client can see that, but whoever
    has the workers can. It goes in, too, as C has the caller make room for it. -/
class execution_server (Server : Type) extends action_cache_server Server where
  max_timeout_seconds : Server → int64_t
  Execute : Server → ExecuteRequest → execution_outcome → Bool → ExecuteResponse × Server × Bool

/-! So that C can call them, as in `spec.external.reapi.Cas.Server`. -/

@[expose] def execution_server.max_timeout_seconds.cModelParams := "1"
@[expose] def execution_server.Execute.cModelParams := "1"
@[expose] def execution_server.Execute.cRefs := "0,3"
