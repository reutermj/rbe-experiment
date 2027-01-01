module

public import CStyle
public import spec.external.reapi.Cas
public import spec.requirements.Cas
import impl.proofs.spec.external.reapi.Cas
import impl.proofs.spec.requirements.Cas
import impl.proofs.spec.model.cluster.Cas

/-! The shards of a cluster follow the rules for a CAS server: each rule says the same of the shards as of the one store that they are
together, and that store is our model. -/

open CStyle.Ext.Api

public section

/-- Proves a rule of the shards from `h`, the same rule of `one_store` of them. -/
local macro "from_one_store " rule:ident h:term : tactic => `(tactic| (
  have h := $h
  simp only [$rule:ident, Cas.names_present_blob, Cas.names_missing_blob, Cas.can_be_read, Cas.is_missing, Cas.read_whole,
    Cas.lists_as_missing, Cas.status_of_Write, Cas.status_of_Read, one_store_Read, one_store_Write, one_store_evict,
    one_store_FindMissingBlobs, one_store_run, one_store_new, cluster_store.provides.cas_server.new_server,
    cluster_store.provides.cas_server.evict_blob, cluster_store.provides.cas_server.Read, cluster_store.provides.cas_server.Write,
    cluster_store.provides.cas_server.FindMissingBlobs, blob_map.provides.cas_server.new_server,
    blob_map.provides.cas_server.evict_blob, blob_map.provides.cas_server.Read, blob_map.provides.cas_server.Write,
    blob_map.provides.cas_server.FindMissingBlobs] at h ⊢
  exact h))

#property prop_FindMissingBlobs_lists_only_what_was_asked_about of cluster_store by
  intro server request d
  from_one_store prop_FindMissingBlobs_lists_only_what_was_asked_about
    (prop_FindMissingBlobs_lists_only_what_was_asked_about.holds.blob_map (one_store server) request d)

#property prop_FindMissingBlobs_lists_no_blob_that_can_be_read of cluster_store by
  intro server request d
  from_one_store prop_FindMissingBlobs_lists_no_blob_that_can_be_read
    (prop_FindMissingBlobs_lists_no_blob_that_can_be_read.holds.blob_map (one_store server) request d)

#property prop_FindMissingBlobs_lists_every_missing_blob of cluster_store by
  intro server request d
  from_one_store prop_FindMissingBlobs_lists_every_missing_blob
    (prop_FindMissingBlobs_lists_every_missing_blob.holds.blob_map (one_store server) request d)

#property prop_Write_rejects_wrong_data of cluster_store by
  intro server S _ requests n
  from_one_store prop_Write_rejects_wrong_data (prop_Write_rejects_wrong_data.holds.blob_map (one_store server) requests n)

#property prop_Write_rejects_a_wrong_offset of cluster_store by
  intro server S _ requests n i
  from_one_store prop_Write_rejects_a_wrong_offset
    (prop_Write_rejects_a_wrong_offset.holds.blob_map (one_store server) requests n i)

#property prop_Write_rejects_pieces_after_the_last of cluster_store by
  intro server S _ requests n i
  from_one_store prop_Write_rejects_pieces_after_the_last
    (prop_Write_rejects_pieces_after_the_last.holds.blob_map (one_store server) requests n i)

#property prop_Write_without_an_end_stores_no_blob of cluster_store by
  intro server S _ requests n
  from_one_store prop_Write_without_an_end_stores_no_blob
    (prop_Write_without_an_end_stores_no_blob.holds.blob_map (one_store server) requests n)

#property prop_Write_stores_what_was_sent of cluster_store by
  intro server S _ requests n
  from_one_store prop_Write_stores_what_was_sent
    (prop_Write_stores_what_was_sent.holds.blob_map (one_store server) requests n)

#property prop_Write_can_be_read of cluster_store by
  intro server S _ requests n
  from_one_store prop_Write_can_be_read (prop_Write_can_be_read.holds.blob_map (one_store server) requests n)

#property prop_Write_of_a_present_blob_succeeds of cluster_store by
  intro server S _ requests n
  from_one_store prop_Write_of_a_present_blob_succeeds (prop_Write_of_a_present_blob_succeeds.holds.blob_map (one_store server) requests n)

#property prop_Read_data_matches_the_digest of cluster_store by
  intro S _ events n d
  from_one_store prop_Read_data_matches_the_digest (prop_Read_data_matches_the_digest.holds.blob_map events n d)

#property prop_Read_of_a_missing_blob_fails of cluster_store by
  intro server request
  from_one_store prop_Read_of_a_missing_blob_fails (prop_Read_of_a_missing_blob_fails.holds.blob_map (one_store server) request)

#property prop_Read_starts_at_the_offset of cluster_store by
  intro server d offset i
  from_one_store prop_Read_starts_at_the_offset (prop_Read_starts_at_the_offset.holds.blob_map (one_store server) d offset i)

#property prop_Read_rejects_an_offset_outside_the_blob of cluster_store by
  intro server d offset
  from_one_store prop_Read_rejects_an_offset_outside_the_blob
    (prop_Read_rejects_an_offset_outside_the_blob.holds.blob_map (one_store server) d offset)

#property prop_Read_rejects_a_negative_limit of cluster_store by
  intro server request
  from_one_store prop_Read_rejects_a_negative_limit (prop_Read_rejects_a_negative_limit.holds.blob_map (one_store server) request)

#property prop_empty_blob_is_always_available of cluster_store by
  intro server
  from_one_store prop_empty_blob_is_always_available (prop_empty_blob_is_always_available.holds.blob_map (one_store server))

#property prop_a_good_upload_succeeds of cluster_store by
  intro execution server S _ requests n
  from_one_store prop_a_good_upload_succeeds (prop_a_good_upload_succeeds.holds.blob_map execution (one_store server) requests n)

#property prop_an_upload_that_is_not_good_is_refused of cluster_store by
  intro execution server S _ requests n
  from_one_store prop_an_upload_that_is_not_good_is_refused
    (prop_an_upload_that_is_not_good_is_refused.holds.blob_map execution (one_store server) requests n)

#property prop_failed_Write_changes_nothing of cluster_store by
  intro server S _ requests n x
  from_one_store prop_failed_Write_changes_nothing (prop_failed_Write_changes_nothing.holds.blob_map (one_store server) requests n x)

#property prop_blobs_are_kept of cluster_store by
  intro server d S _ later n
  from_one_store prop_blobs_are_kept (prop_blobs_are_kept.holds.blob_map (one_store server) d later n)

#property prop_evicted_blobs_are_gone of cluster_store by
  intro server d
  from_one_store prop_evicted_blobs_are_gone (prop_evicted_blobs_are_gone.holds.blob_map (one_store server) d)

#property prop_Read_of_a_missing_blob_is_NOT_FOUND of cluster_store by
  intro server d offset
  from_one_store prop_Read_of_a_missing_blob_is_NOT_FOUND
    (prop_Read_of_a_missing_blob_is_NOT_FOUND.holds.blob_map (one_store server) d offset)

#property prop_Read_succeeds_from_any_offset of cluster_store by
  intro server d offset
  from_one_store prop_Read_succeeds_from_any_offset (prop_Read_succeeds_from_any_offset.holds.blob_map (one_store server) d offset)

#property prop_failed_Read_returns_nothing of cluster_store by
  intro server request response i
  from_one_store prop_failed_Read_returns_nothing (prop_failed_Read_returns_nothing.holds.blob_map (one_store server) request response i)

#property prop_Read_does_not_support_a_limit of cluster_store by
  intro server request
  from_one_store prop_Read_does_not_support_a_limit (prop_Read_does_not_support_a_limit.holds.blob_map (one_store server) request)
