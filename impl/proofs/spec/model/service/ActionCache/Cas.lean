module

public import CStyle
public import spec.external.reapi.Cas
public import spec.requirements.Cas
public import spec.model.service.ActionCache.Server
public import impl.proofs.Rules
public meta import impl.proofs.Rules
import impl.proofs.spec.external.reapi.Cas
import impl.proofs.spec.requirements.Cas
import impl.proofs.spec.model.service.ActionCache.Server

/-! Our model of one server, which also has an action cache, follows the rules for a CAS server: each rule says the same of it as of its
CAS. -/

open CStyle.Ext.Api

public section

/-- Proves a rule of the server from `h`, the same rule of its CAS. -/
local macro "from_its_cas " rule:ident h:term : tactic => `(tactic| (
  have h := $h
  simp only [$rule:ident, Cas.names_present_blob, Cas.names_missing_blob, Cas.can_be_read, Cas.is_missing, Cas.read_whole,
    Cas.lists_as_missing, Cas.status_of_Write, Cas.status_of_Read, one_server_Read, one_server_Write, one_server_evict,
    one_server_FindMissingBlobs, one_server_run, one_server_new, cas_server_new, cas_server_evict,
    cas_server_Read, cas_server_Write, cas_server_FindMissingBlobs] at h ⊢
  exact h))

#property prop_FindMissingBlobs_lists_only_what_was_asked_about of one_server by
  intro server request d
  from_its_cas prop_FindMissingBlobs_lists_only_what_was_asked_about
    (prop_FindMissingBlobs_lists_only_what_was_asked_about.holds server.cas request d)

#property prop_FindMissingBlobs_lists_no_blob_that_can_be_read of one_server by
  intro server request d
  from_its_cas prop_FindMissingBlobs_lists_no_blob_that_can_be_read
    (prop_FindMissingBlobs_lists_no_blob_that_can_be_read.holds server.cas request d)

#property prop_FindMissingBlobs_lists_every_missing_blob of one_server by
  intro server request d
  from_its_cas prop_FindMissingBlobs_lists_every_missing_blob
    (prop_FindMissingBlobs_lists_every_missing_blob.holds server.cas request d)

#property prop_Write_rejects_wrong_data of one_server by
  intro server S _ requests n
  from_its_cas prop_Write_rejects_wrong_data (prop_Write_rejects_wrong_data.holds server.cas requests n)

#property prop_Write_rejects_a_wrong_offset of one_server by
  intro server S _ requests n i
  from_its_cas prop_Write_rejects_a_wrong_offset
    (prop_Write_rejects_a_wrong_offset.holds server.cas requests n i)

#property prop_Write_rejects_pieces_after_the_last of one_server by
  intro server S _ requests n i
  from_its_cas prop_Write_rejects_pieces_after_the_last
    (prop_Write_rejects_pieces_after_the_last.holds server.cas requests n i)

#property prop_Write_without_an_end_stores_no_blob of one_server by
  intro server S _ requests n
  from_its_cas prop_Write_without_an_end_stores_no_blob
    (prop_Write_without_an_end_stores_no_blob.holds server.cas requests n)

#property prop_Write_stores_what_was_sent of one_server by
  intro server S _ requests n
  from_its_cas prop_Write_stores_what_was_sent
    (prop_Write_stores_what_was_sent.holds server.cas requests n)

#property prop_Write_can_be_read of one_server by
  intro server S _ requests n
  from_its_cas prop_Write_can_be_read (prop_Write_can_be_read.holds server.cas requests n)

#property prop_Write_of_a_present_blob_succeeds of one_server by
  intro server S _ requests n
  from_its_cas prop_Write_of_a_present_blob_succeeds (prop_Write_of_a_present_blob_succeeds.holds server.cas requests n)

#property prop_Read_data_matches_the_digest of one_server by
  intro S _ events n d
  from_its_cas prop_Read_data_matches_the_digest (prop_Read_data_matches_the_digest.holds events n d)

#property prop_Read_of_a_missing_blob_fails of one_server by
  intro server request
  from_its_cas prop_Read_of_a_missing_blob_fails (prop_Read_of_a_missing_blob_fails.holds server.cas request)

#property prop_Read_starts_at_the_offset of one_server by
  intro server d offset i
  from_its_cas prop_Read_starts_at_the_offset (prop_Read_starts_at_the_offset.holds server.cas d offset i)

#property prop_Read_rejects_an_offset_outside_the_blob of one_server by
  intro server d offset
  from_its_cas prop_Read_rejects_an_offset_outside_the_blob
    (prop_Read_rejects_an_offset_outside_the_blob.holds server.cas d offset)

#property prop_Read_rejects_a_negative_limit of one_server by
  intro server request
  from_its_cas prop_Read_rejects_a_negative_limit (prop_Read_rejects_a_negative_limit.holds server.cas request)

#property prop_empty_blob_is_always_available of one_server by
  intro server
  from_its_cas prop_empty_blob_is_always_available (prop_empty_blob_is_always_available.holds server.cas)

#property prop_a_good_upload_succeeds of one_server by
  intro execution server S _ requests n
  from_its_cas prop_a_good_upload_succeeds (prop_a_good_upload_succeeds.holds execution server.cas requests n)

#property prop_an_upload_that_is_not_good_is_refused of one_server by
  intro execution server S _ requests n
  from_its_cas prop_an_upload_that_is_not_good_is_refused (prop_an_upload_that_is_not_good_is_refused.holds execution server.cas requests n)

#property prop_failed_Write_changes_nothing of one_server by
  intro server S _ requests n x
  from_its_cas prop_failed_Write_changes_nothing (prop_failed_Write_changes_nothing.holds server.cas requests n x)

#property prop_blobs_are_kept of one_server by
  intro server d S _ later n
  from_its_cas prop_blobs_are_kept (prop_blobs_are_kept.holds server.cas d later n)

#property prop_evicted_blobs_are_gone of one_server by
  intro server d
  from_its_cas prop_evicted_blobs_are_gone (prop_evicted_blobs_are_gone.holds server.cas d)

#property prop_Read_of_a_missing_blob_is_NOT_FOUND of one_server by
  intro server d offset
  from_its_cas prop_Read_of_a_missing_blob_is_NOT_FOUND (prop_Read_of_a_missing_blob_is_NOT_FOUND.holds server.cas d offset)

#property prop_Read_succeeds_from_any_offset of one_server by
  intro server d offset
  from_its_cas prop_Read_succeeds_from_any_offset (prop_Read_succeeds_from_any_offset.holds server.cas d offset)

#property prop_failed_Read_returns_nothing of one_server by
  intro server request response i
  from_its_cas prop_failed_Read_returns_nothing (prop_failed_Read_returns_nothing.holds server.cas request response i)

#property prop_Read_does_not_support_a_limit of one_server by
  intro server request
  from_its_cas prop_Read_does_not_support_a_limit (prop_Read_does_not_support_a_limit.holds server.cas request)
