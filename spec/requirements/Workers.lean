module

public import CStyle
public import spec.model.cluster.Execution

/-! # Our rules for workers

How often an action may lose the worker that runs it. Workers are not REAPI's: to a client, a server with workers is like any other. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- An action may lose 3 workers, and then it is given up.
--
-- Why: our choice. An action whose worker went away runs again on another. But it may be why they go, so not for ever. It is exact, as the
-- README tells users that an action takes three workers down and no more.
--
-- Not covered: what becomes of it then. See `spec.claims.Lost`.
bool prop_the_most_lost_workers_are_3(void) {
  return MAX_LOST_WORKERS == 3;
}
