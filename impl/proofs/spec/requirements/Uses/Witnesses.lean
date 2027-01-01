module

public import CStyle
public import spec.requirements.Uses

/-! The witnesses of `spec.requirements.Uses`. They run the model, which takes long: here, nothing else waits for that. -/

open CStyle.Ext.Api

public section

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.
set_option maxRecDepth 100000

#witness witness_the_latest_used_stay_if_they_fit
#witness witness_FindMissingBlobs_keeps_the_blob
#witness witness_Read_keeps_the_blob
#witness witness_Write_keeps_the_blob
#witness witness_GetActionResult_keeps_the_result
#witness witness_GetActionResult_keeps_its_blobs
#witness witness_UpdateActionResult_keeps_the_result
