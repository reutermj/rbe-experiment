module

public import spec.claims.ActionCache
public import impl.proofs.ActionCache
import all spec.claims.ActionCache
import all spec.claims.Inputs
import all spec.claims.Fetched
import all impl.Messages
import all impl.Shards
import all spec.model.wire.Protobuf

/-! Proves the properties of `spec.claims.ActionCache`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api ActionCache

public section

/-! ## `GetActionResult` -/

/-- What the properties assume of the blobs ties them to the model's. -/
theorem trees_in_the_model {s : stored_blobs} (h : are_trees_decoded_as_in_the_model s = true) :
    Ties (Inputs.blobs_in_the_model s) (Inputs.blob? s) := by
  have all (d : Digest) (data : ByteArray) (hd : Inputs.blob? s d = some data) : (d, data) ∈ (Store.emptyDigest, .empty) :: s := by
    unfold Inputs.blob? at hd
    split at hd
    · rename_i he; cases hd; rw [he]; exact List.mem_cons_self
    · obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.mp hd
      rw [h]; simp
  have each (d : Digest) (data : ByteArray) (hd : Inputs.blob? s d = some data) := List.all_eq_true.mp h _ (all d data hd)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at each
  refine ⟨fun d => ?_, fun d data hd => (each d data hd).1.1, fun d data hd => (each d data hd).1.2, fun d data files hd hx => ?_⟩
  · rw [← Store.emptyDigest_eq]
    simp only [Inputs.blob?, Inputs.blobs_in_the_model]
    split <;> rfl
  · simpa [hx] using (each d data hd).2

/-- Both ways in which the server looks for several blobs look for all of them. -/
theorem both_ask_all {s : stored_blobs} (with_shards : Bool) : AsksAll (Inputs.blob? s) fun digests =>
    if with_shards then Shards.hasAll (found (Inputs.blob? s)) digests.toList else oneByOne (Inputs.blob? s) digests := by
  cases with_shards
  · exact oneByOne_asks
  · exact shards_ask (by simp [Inputs.blob?])

/-- What is assumed of a result, in the words of `get_is_the_models`. -/
theorem counted {result : stored_result} (h : has_files_that_can_be_counted result = true) (data : ByteArray) (r : Messages.ResultBlobs)
    (hd : result = some data) (hr : Messages.actionResultBlobs data = some r) : r.files.size < 2 ^ 32 ∧ r.trees.size < 2 ^ 32 := by
  simpa [has_files_that_can_be_counted, hd, hr] using h

#property prop_GetActionResult_answers_as_the_models by
  intro s result with_shards others request
  simp only [prop_GetActionResult_answers_as_the_models]
  by_cases h1 : are_trees_decoded_as_in_the_model s = true
  · by_cases h2 : has_files_that_can_be_counted result = true
    · obtain ⟨given, e, h⟩ := get_is_the_models (trees_in_the_model h1) (both_ask_all with_shards)
        (with_stored others request.action_digest result) request default result (by simp [with_stored]) (counted h2)
      have e' : ActionCache.GetActionResult (with_stored others request.action_digest result) (Inputs.blobs_in_the_model s) request
          default = (status_of s result with_shards, given) := e
      have h' : status_of s result with_shards = RPC_OK → gives s result with_shards given = true := fun ok => by
        have := (if_pos (c := (status_of s result with_shards) = RPC_OK) ok) ▸ h
        simpa [gives, answer] using this.1
      simp only [CStyle.CCond.isTrue, h1, h2]
      by_cases ok : status_of s result with_shards = RPC_OK <;> simp_all
    · simp [CStyle.CCond.isTrue, h1, h2]
  · simp [CStyle.CCond.isTrue, h1]

#property prop_GetActionResult_looks_up_all_that_its_result_refers_to by
  intro s result with_shards d
  simp only [prop_GetActionResult_looks_up_all_that_its_result_refers_to]
  by_cases h1 : are_trees_decoded_as_in_the_model s = true
  · by_cases h2 : has_files_that_can_be_counted result = true
    · by_cases ok : status_of s result with_shards = RPC_OK
      · have key : ActionResult.refers_to (Inputs.blobs_in_the_model s) (result_stored result) d = true →
            (is_of_empty_blob d || is_looked_up s result with_shards d) = true := by
          intro refers
          obtain ⟨given, e, h⟩ := get_is_the_models (trees_in_the_model h1) (both_ask_all with_shards)
            (with_stored default default result) ⟨default⟩ default result (by simp [with_stored]) (counted h2)
          have ok' : (answer s result with_shards).1.1 = RPC_OK := ok
          have same : result_stored result = given := by
            rw [GetActionResult_eq] at e
            have hf : (with_stored default default result).find default = result.bind toModel := by simp [with_stored]
            have e : _ = ((answer s result with_shards).1.1, given) := e
            simp only [hf, ok'] at e
            cases hb : result.bind toModel with
            | none => simp [hb] at e; exact absurd e.1 (by decide)
            | some r =>
              simp only [hb] at e
              split at e
              · simpa [result_stored, hb] using (Prod.mk.inj e).2
              · exact absurd (Prod.mk.inj e).1 (by decide)
          have h := (if_pos (c := (answer s result with_shards).1.1 = RPC_OK) ok') ▸ h
          have := h.2 d (same ▸ refers)
          simpa [is_of_empty_blob, is_looked_up, answer] using this
        by_cases refers : ActionResult.refers_to (Inputs.blobs_in_the_model s) (result_stored result) d = true
        · have := key refers
          simp only [Bool.or_eq_true] at this
          simp [CStyle.CCond.isTrue, h1, h2, ok, refers, this]
        · simp [CStyle.CCond.isTrue, h1, h2, ok, refers]
      · simp [CStyle.CCond.isTrue, h1, h2, ok]
    · simp [CStyle.CCond.isTrue, h1, h2]
  · simp [CStyle.CCond.isTrue, h1]

theorem within (s : stored_blobs) (result : stored_result) (with_shards : Bool) (room : UInt64) :
    (∃ need, answer_within s result with_shards room = (.error need, []) ∧ room.toNat < need) ∨
      answer_within s result with_shards room = (.ok (answer s result with_shards).1, (answer s result with_shards).2) := by
  have fetched : (if with_shards then Fetched.answer room.toNat result else .ok result) = .ok result ∨
      ∃ need, (if with_shards then Fetched.answer room.toNat result else .ok result) = .error need ∧ room.toNat < need := by
    cases with_shards
    · exact .inl rfl
    · cases result with
      | none => exact .inl rfl
      | some data =>
        by_cases h : data.size ≤ room.toNat
        · exact .inl (by simp [Fetched.answer, Shards.fits, h])
        · exact .inr ⟨data.size, by simp [Fetched.answer, Shards.fits, h], by omega⟩
  unfold answer_within getWithin
  rcases fetched with h | ⟨need, h, more⟩
  · simp only [h, pure_bind]
    by_cases hr : roomFor (ActionCache.find result) > room.toNat
    · exact .inl ⟨_, by simp only [hr, if_true]; rfl, hr⟩
    · refine .inr ?_
      simp only [hr, if_false]
      rfl
  · simp only [h, pure_bind]
    exact .inl ⟨need, rfl, more⟩

#property prop_a_call_asks_for_more_room_or_does_as_without_a_limit by
  intro s result with_shards room
  rcases within s result with_shards room with ⟨need, h, more⟩ | h
  · simp [prop_a_call_asks_for_more_room_or_does_as_without_a_limit, asks_for_more_room, h, more]
  · simp [prop_a_call_asks_for_more_room_or_does_as_without_a_limit, does_as_without_a_limit, h]

#property prop_a_call_without_shards_asks_for_what_it_needs by
  intro s result room
  have key : asks_for_more_room s result false room = true → asks_for_the_result_and_a_tree s result room = true := by
    have e : answer_within s result false room = if roomFor (ActionCache.find result) > room.toNat
        then (.error (roomFor (ActionCache.find result)), []) else (.ok (answer s result false).1, (answer s result false).2) := by
      unfold answer_within getWithin
      simp only [Bool.false_eq_true, if_false, pure_bind]
      split <;> rfl
    intro asks
    rw [asks_for_more_room, e] at asks
    rw [asks_for_the_result_and_a_tree, e]
    by_cases hr : roomFor (ActionCache.find result) > room.toNat
    · simp only [if_pos hr]
      cases hf : ActionCache.find result with
      | none => rw [hf] at hr; exact absurd hr (Nat.not_lt_zero _)
      | some found => simp [roomFor]
    · simp [if_neg hr] at asks
  cases h : asks_for_more_room s result false room <;>
    simp_all [prop_a_call_without_shards_asks_for_what_it_needs, CStyle.CCond.isTrue]

/-! ## `UpdateActionResult` -/

theorem updated (message : encoded_message) (has_room : Bool) : (update (recordedPut fun _ => has_room) message).run [] =
    if can_be_decoded message then (if has_room then RPC_OK else RPC_RESOURCE_EXHAUSTED, [message]) else (RPC_INVALID_ARGUMENT, []) := by
  rw [update_eq, can_be_decoded]
  cases toModel message <;> simp

#property prop_a_result_that_cannot_be_decoded_is_refused by
  intro message has_room
  cases h : can_be_decoded message <;>
    simp [prop_a_result_that_cannot_be_decoded_is_refused, CStyle.CCond.isTrue, h, status_of_update, stores_nothing, updated]

#property prop_a_result_that_can_be_decoded_is_stored_as_it_came by
  intro message has_room
  cases h : can_be_decoded message <;>
    simp [prop_a_result_that_can_be_decoded_is_stored_as_it_came, CStyle.CCond.isTrue, h, stores_it_once, updated]

#property prop_UpdateActionResult_is_RESOURCE_EXHAUSTED_only_without_room by
  intro message has_room
  cases h : can_be_decoded message <;> cases has_room <;>
    simp [prop_UpdateActionResult_is_RESOURCE_EXHAUSTED_only_without_room, CStyle.CCond.isTrue, h, status_of_update, updated]

#property prop_the_model_has_and_gives_back_what_a_message_says by
  intro ac action message other
  cases h : can_be_decoded message
  · simp [prop_the_model_has_and_gives_back_what_a_message_says, CStyle.CCond.isTrue, h]
  · obtain ⟨result, hr⟩ := Option.isSome_iff_exists.mp h
    simp [prop_the_model_has_and_gives_back_what_a_message_says, CStyle.CCond.isTrue, h, UpdateActionResult_eq,
      request_for, is_same_result, has_same_for, with_stored, action_map_put, result_stored, ActionCache.stored, hr]

/-! ## Examples -/

theorem fields_of_nothing : Messages.fields .empty = some ⟨.ofByteArray .empty, #[]⟩ := by
  unfold Messages.fields Messages.fieldsOf
  simp only [forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp [Bytes.ofByteArray]

theorem nothing_decoded : Messages.actionResultBlobs .empty = some ⟨#[], none, none, #[]⟩ := by
  simp [Messages.actionResultBlobs, fields_of_nothing, Messages.repeated, Messages.submessage]

theorem cut_off_field : (Protobuf.field_decode (ByteArray.mk #[18]) 1 0 default).1 = false := by c_eval

theorem cut_off_decoded : Messages.actionResultBlobs example_cut_off = none := by
  have h : (Protobuf.field_decode (Bytes.ofByteArray ⟨#[18]⟩).buffer (Bytes.ofByteArray ⟨#[18]⟩).stop.toUInt64
    (Bytes.ofByteArray ⟨#[18]⟩).start.toUInt64 default).1 = false := cut_off_field
  have h' : (Bytes.ofByteArray ⟨#[18]⟩).start.toUInt64 < (Bytes.ofByteArray ⟨#[18]⟩).stop.toUInt64 := by decide
  have : Messages.fields example_cut_off = none := by
    unfold Messages.fields Messages.fieldsOf example_cut_off
    simp only [forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp [h, h']
  simp [Messages.actionResultBlobs, this]

#property prop_a_message_that_is_cut_off_cannot_be_decoded by
  simp [prop_a_message_that_is_cut_off_cannot_be_decoded, CStyle.CCond.isTrue, can_be_decoded, toModel, example_says_nothing,
    nothing_decoded, cut_off_decoded]

#property prop_a_result_without_files_is_given by
  intro with_shards
  have h : ActionCache.find (some .empty) = some (.empty, ⟨#[], none, none, #[]⟩) := by simp [ActionCache.find, nothing_decoded]
  have h' : ActionCache.find (some example_cut_off) = none := by simp [ActionCache.find, cut_off_decoded]
  have h0 : ActionCache.find none = none := rfl
  have none_to_look_up : Shards.hasAll (found (Inputs.blob? no_blobs)) [] = pure true := by simp [Shards.hasAll]
  have run {α : Type} (x : α) : (pure x : Id α) = x := rfl
  cases with_shards <;>
    simp [prop_a_result_without_files_is_given, CStyle.CCond.isTrue, status_of, answer, ActionCache.stored, no_result, example_says_nothing,
      h, h', h0, ActionCache.get, complete, oneByOne, none_to_look_up, run] <;>
    rfl
