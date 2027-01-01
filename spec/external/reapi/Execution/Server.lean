module

public import CStyle
public import spec.external.reapi.Execution.Messages
public import spec.external.reapi.ActionCache.Server

/-! # What a server that runs actions is

It has a CAS, which its clients upload actions to, and an action cache, which it puts results into. The rules for it are in
`spec.external.reapi.Execution`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

#header execution_server {
  -- It is a server with an action cache that has more calls.
  typedef action_cache_server execution_server;

  -- Runs an action for a client, or finds its result: the whole call, from the request to the last answer. Two things in it are not said
  -- between client and server:
  --
  -- - `outcome` is what comes of the command if it runs. The server does not choose it, and neither do the rules.
  -- - `ran` is whether the command ran for this answer, and was not only looked up or refused. No client can see that, but whoever has the
  --   workers can.
  ExecuteResponse Execute(execution_server *server, ExecuteRequest request, const execution_outcome outcome, bool *ran);

  -- This is not a call of REAPI: the longest that the server lets a command run, in seconds. It is the server's choice.
  int64_t max_timeout_seconds(const execution_server *server);
}
