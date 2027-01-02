module

public import spec.claims.Requested
public import impl.proofs.spec.model.service.Cas
import all spec.claims.Requested
import all impl.Requested

/-! Proves the properties of `spec.claims.Requested`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Requested

public section

theorem not_within (most : Int64) (d : Digest) : (!Execution.isWithin most d) = true ↔ d.size_bytes < 0 ∨ d.size_bytes > most := by
  simp [Execution.isWithin, Int64.not_le, Classical.or_iff_not_imp_left]

/-- What reading one message comes to: by the size, and then by what is stored. -/
theorem readMessage_eq (s : stored_messages) (most : Int64) (why : String) (d : Digest) :
    (Execution.readMessage (m := StateM (List Digest)) (look s) most why d) [] =
      if d.size_bytes < 0 ∨ d.size_bytes > most then (.error { status := RPC_INVALID_ARGUMENT, message := why }, [])
      else (match s d with | some data => .ok data | none => .error (Execution.missing #[d]), [d]) := by
  by_cases h : d.size_bytes < 0 ∨ d.size_bytes > most
  · simp only [Execution.readMessage, not_within, h, ite_true]; rfl
  · simp only [Execution.readMessage, not_within, h, ite_false]
    change (match s d with
      | some data => (pure (Except.ok data) : StateM (List Digest) (Except Messages.Executed ByteArray))
      | none => pure (.error (Execution.missing #[d]))) [d] = _
    cases s d <;> rfl

theorem too_large_iff (kind : message_kind) (d : Digest) : is_too_large kind d = true ↔
    d.size_bytes < 0 ∨ d.size_bytes > if kind == ACTION_MESSAGE then Execution.maxAction else Execution.maxCommand := by
  by_cases hk : kind == ACTION_MESSAGE <;>
    simp [is_too_large, hk, Execution.maxAction, Execution.maxCommand] <;> rfl

/-- The same for both kinds. -/
theorem read_cases (kind : message_kind) (s : stored_messages) (d : Digest) :
    (is_too_large kind d = true ∧ ∃ why, Requested.read kind s d = ⟨.error { status := RPC_INVALID_ARGUMENT, message := why }, []⟩) ∨
    (is_too_large kind d = false ∧ Requested.read kind s d =
      ⟨match s d with | some data => .ok data | none => .error (Execution.missing #[d]), [d]⟩) := by
  have h := too_large_iff kind d
  by_cases hk : kind == ACTION_MESSAGE <;> simp only [hk, ite_true, ite_false, Bool.false_eq_true] at h <;>
    cases hl : is_too_large kind d <;> rw [hl] at h
  all_goals simp only [Bool.false_eq_true, false_iff, true_iff] at h
  all_goals simp only [Requested.read, hk, ite_true, ite_false, Bool.false_eq_true, StateT.run, Id.run, Execution.readAction,
    Execution.readCommand, readMessage_eq, h]
  · exact .inr ⟨trivial, trivial⟩
  · exact .inl ⟨trivial, _, rfl⟩
  · exact .inr ⟨trivial, trivial⟩
  · exact .inl ⟨trivial, _, rfl⟩

#property prop_only_a_message_within_its_limit_is_looked_up by
  intro kind s d any
  rcases read_cases kind s d with ⟨_, _, hr⟩ | ⟨h, hr⟩
  · simp [prop_only_a_message_within_its_limit_is_looked_up, hr, was_looked_up, CStyle.CCond.isTrue]
  · by_cases ha : any = d
    · subst ha
      simp [prop_only_a_message_within_its_limit_is_looked_up, h, is_same_digest_eq, CStyle.CCond.isTrue]
    · simp [prop_only_a_message_within_its_limit_is_looked_up, hr, was_looked_up, ha, CStyle.CCond.isTrue]

#property prop_a_message_that_is_too_large_is_refused_for_good by
  intro kind s d
  rcases read_cases kind s d with ⟨h, _, hr⟩ | ⟨h, hr⟩ <;>
    simp [prop_a_message_that_is_too_large_is_refused_for_good, h, hr, is_refused_with, names_no_missing_blob, CStyle.CCond.isTrue]
  all_goals decide

#property prop_a_message_within_its_limit_is_read_if_it_is_stored by
  intro kind s d
  rcases read_cases kind s d with ⟨h, _, hr⟩ | ⟨h, hr⟩ <;> cases hs : s d <;>
    simp [prop_a_message_within_its_limit_is_read_if_it_is_stored, h, hr, hs, is_stored, gives_what_is_stored,
      Except.toOption, CStyle.CCond.isTrue]

#property prop_a_message_within_its_limit_is_named_if_it_is_missing by
  intro kind s d
  rcases read_cases kind s d with ⟨h, _, hr⟩ | ⟨h, hr⟩ <;> cases hs : s d <;>
    simp [prop_a_message_within_its_limit_is_named_if_it_is_missing, h, hr, hs, is_stored, is_refused_with, names_as_missing_only,
      Execution.missing, CStyle.CCond.isTrue]
  rfl

#witness witness_a_byte_too_many
#witness witness_the_largest_messages

end
