module

public import CStyle
public import spec.external.reapi.ActionResult

/-! # Messages of the action cache

What a client sends to the action cache. Both calls answer with an `ActionResult`.

Left out of both requests: the instance name and the digest function, as a server here has one of each. And what `GetActionResultRequest`
says of outputs that a client wants in the message itself, which is "A hint to the server" alone. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Asks for the result of an action.
typedef struct {
  Digest action_digest;
} GetActionResultRequest;

-- Uploads the result of an action.
typedef lean struct {
  Digest action_digest;
  ActionResult action_result;
} UpdateActionResultRequest;
