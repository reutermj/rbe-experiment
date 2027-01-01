module

public import CStyle
public import spec.requirements.Eviction
public import impl.proofs.spec.model.storage.History
import Std.Tactic.Do

/-! Proofs of the properties in `spec.requirements.Eviction`. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

section
variable {S : Type} [CArray S index_event]

theorem after (limit : uint64_t) (events : S) (n : uint64_t) :
    Held limit n.toNat (fun key => used_after limit events key n.toNat)
      (started (fun i => (event_at events i).kind = INDEX_START_GROUP) n.toNat)
      (index_run (index_new limit) events n).2 := by
  rw [index_run_eq]
  exact inv_after limit events _ (UInt64.toNat_lt n)

theorem last_use_lt (limit : uint64_t) (events : S) (n : uint64_t) (a b : index_key) :
    index_last_use limit events n a < index_last_use limit events n b ↔
      used_after limit events a n.toNat < used_after limit events b n.toNat := by
  rw [UInt64.lt_iff_toNat_lt, index_last_use_eq, index_last_use_eq]

theorem run_next (ix : storage_index) (events : S) {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) :
    (index_run ix events (n + 1)).2 =
      (index_apply (index_run ix events n).2 (CArray.get events n.toNat)).2 := by
  rw [index_run_eq, index_run_eq, next_toNat hn, index_after, event_at_toNat]

end

theorem has_congr {ix ix' : storage_index} (hw : ix.Wf) (hw' : ix'.Wf) (key : index_key)
    (h : (∃ e ∈ ix'.ents, e.key = key) ↔ ∃ e ∈ ix.ents, e.key = key) : index_has ix' key = index_has ix key := by
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, index_has_iff _ _ hw', h]

#property prop_memory_stays_within_the_limit by
  intro limit S _ events n
  have h := after limit events n
  simp only [prop_memory_stays_within_the_limit]
  exact (index_fits_iff _ h.wf limit).mpr h.bytes

#property prop_each_key_has_one_entry by
  intro limit S _ events n i j
  have h := after limit events n
  simp only [prop_each_key_has_one_entry]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hi : i < j
  · by_cases hj : j < ix.n
    · simp [index_key_equal_eq, keys_differ h.wf h.keys hi hj]
    · simp [UInt64.not_lt.mp hj]
  · simp [UInt64.not_lt.mp hi]

#property prop_put_succeeds_if_it_can_fit by
  intro limit S _ events n key size
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_put_succeeds_if_it_can_fit, hn]
  have h := after limit events n
  simp only [prop_put_succeeds_if_it_can_fit]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hs : size ≤ ix.limit
  · obtain ⟨g, p⟩ := h.put_spec (room hn) key size hs
    have h' := h.put (room hn) key size hs
    have hm : (⟨key, size, ix.newest⟩ : index_entry) ∈ (index_put ix key size).2.ents := by
      rw [p.ents]; simp
    have h1 := (index_has_iff _ key h'.wf).mpr ⟨_, hm, rfl⟩
    have h2 := (index_size_eq _ key h'.wf h'.keys).trans (look_of_mem h'.keys hm)
    have h3 : ¬ limit < size := by rw [h.limit] at hs; simpa using hs
    simp [h1, h2, h3, p.ok]
  · have h3 : limit < size := by rw [h.limit] at hs; simpa using hs
    simp [index_put_refused _ _ _ hs, h3]

#property prop_eviction_is_oldest_first by
  intro limit S _ events n kept gone
  have h := after limit events n
  simp only [prop_eviction_is_oldest_first, last_use_lt]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hk : index_has ix kept = true
  · by_cases hg : index_has ix gone = true
    · simp [hg]
    · obtain ⟨e, he, rfl⟩ := (index_has_iff _ _ h.wf).mp hk
      have := h.gone e he gone fun a ha hak => hg ((index_has_iff _ _ h.wf).mpr ⟨a, ha, hak⟩)
      simp [this]
  · simp [hk]

#property prop_nothing_is_evicted_while_it_fits by
  intro limit S _ events n key size other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_nothing_is_evicted_while_it_fits, hn]
  have h := after limit events n
  simp only [prop_nothing_is_evicted_while_it_fits, index_key_equal_eq]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hko : key = other
  · simp [hko]
  rw [index_bytes_eq _ h.wf, index_size_eq _ key h.wf h.keys, index_size_eq _ other h.wf h.keys]
  by_cases hs : size ≤ limit
  · by_cases hf : sizes ix.ents - look ix.ents key ≤ limit - size
    · rw [← h.limit] at hs hf
      obtain ⟨g, p⟩ := h.put_spec (room hn) key size hs
      have h' := h.put (room hn) key size hs
      have ha := p.all hf
      have h1 : index_has (index_put ix key size).2 other = index_has ix other := by
        refine has_congr h.wf h'.wf other ⟨?_, ?_⟩ <;> rw [ha]
        · rintro ⟨e, he, rfl⟩
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at he
          rcases he with ⟨he, -⟩ | rfl
          · exact ⟨e, he, rfl⟩
          · exact absurd rfl hko
        · rintro ⟨e, he, rfl⟩
          exact ⟨e, by simp [he, Ne.symm hko], rfl⟩
      have h2 : look (index_put ix key size).2.ents other = look ix.ents other := by
        have hfind : ∀ es : List index_entry,
            (es.filter fun e => e.key != key).find? (fun e => e.key == other) = es.find? fun e => e.key == other := by
          intro es
          rw [List.find?_filter]
          congr 1
          funext e
          by_cases he : e.key = other <;> simp [he, Ne.symm hko]
        rw [ha]
        simp [look, List.find?_append, hfind, hko]
      have h3 : sizes (index_put ix key size).2.ents = sizes ix.ents - look ix.ents key + size := by
        rw [ha, sizes_append, sizes_without _ _ h.keys]
      rw [index_bytes_eq _ h'.wf, index_size_eq _ other h'.wf h'.keys, h1, h2, h3]
      simp
    · have : limit - size < sizes ix.ents - look ix.ents key := by simpa using hf
      simp [this]
  · have : limit < size := by simpa using hs
    simp [this]

#property prop_storing_only_evicts_others by
  intro limit S _ events n key size other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_storing_only_evicts_others, hn]
  have h := after limit events n
  simp only [prop_storing_only_evicts_others, index_key_equal_eq]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hko : key = other
  · simp [hko]
  by_cases hs : size ≤ ix.limit
  · obtain ⟨g, p⟩ := h.put_spec (room hn) key size hs
    have h' := h.put (room hn) key size hs
    by_cases ho : index_has (index_put ix key size).2 other = true
    · obtain ⟨e, he, rfl⟩ := (index_has_iff _ _ h'.wf).mp ho
      have hin : e ∈ ix.ents := by
        have := he
        rw [p.ents] at this
        simp only [List.mem_append, List.mem_filter, List.mem_singleton] at this
        rcases this with ⟨h, -⟩ | rfl
        · exact h
        · exact absurd rfl hko
      have h1 : index_has ix e.key = true := (index_has_iff _ _ h.wf).mpr ⟨e, hin, rfl⟩
      rw [index_size_eq _ _ h'.wf h'.keys, index_size_eq _ _ h.wf h.keys, look_of_mem h'.keys he,
        look_of_mem h.keys hin]
      simp [ho, h1]
    · simp [ho, hko]
  · simp only [index_put_refused _ _ _ hs, hko]
    cases h1 : index_has ix other <;> simp [hn]

#property prop_the_latest_used_stay by
  intro limit S _ events n start key size other
  have held := after limit events n
  generalize h : prop_the_latest_used_stay limit events n start key size other = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up ((index_run (index_new limit) events n).2.n.toNat - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = events ∧ s.2.1 = (index_run (index_new limit) events n).2 ∧ s.2.2.2 ≤ s.2.1.n ∧
        s.2.2.1 = sizes ((s.2.1.entries.toList.take s.2.2.2.toNat).filter fun e =>
          e.key != key && decide (start.toNat < used_after limit events e.key n.toNat))⌝
    | .inr s => ⌜s.1 = events ∧ s.2.1 = (index_run (index_new limit) events n).2 ∧
        s.2.2.1 = sizes (s.2.1.ents.filter fun e =>
          e.key != key && decide (start.toNat < used_after limit events e.key n.toNat))⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ hk _ _ _ hc hinv
    obtain ⟨hv, h0, h1, _, h3⟩ := hinv
    have hi' : s.2.2.2 < s.2.1.n := by simpa +zetaDelta using hi
    have hk' : s.2.1.entries[s.2.2.2.toNat]!.key ≠ key := by simpa +zetaDelta [index_key_equal_eq] using hk
    have hc' := hc
    simp +zetaDelta only [gt_iff_lt, h0, UInt64.lt_iff_toNat_lt, index_last_use_eq] at hc'
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    rw [h1] at this
    refine ⟨_, rfl, ?_, h0, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = sizes (List.filter _ (List.take (s.2.2.2 + 1).toNat s.2.1.entries.toList))
      rw [hs, storage_index.next _ (h1 ▸ held.wf) hi', List.filter_append]
      first
      | rw [List.filter_cons_of_pos (by simpa [hk'] using hc'), List.filter_nil, sizes_append, ← h3]
        rfl
      | rw [List.filter_cons_of_neg (by simpa [hk'] using hc'), List.filter_nil, List.append_nil, ← h3]
  case vc4 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ hk _ _ hinv
    obtain ⟨hv, h0, h1, _, h3⟩ := hinv
    have hi' : s.2.2.2 < s.2.1.n := by simpa +zetaDelta using hi
    have hk' : s.2.1.entries[s.2.2.2.toNat]!.key = key := by simpa +zetaDelta [index_key_equal_eq] using hk
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    rw [h1] at this
    refine ⟨_, rfl, ?_, h0, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = sizes (List.filter _ (List.take (s.2.2.2 + 1).toNat s.2.1.entries.toList))
      rw [hs, storage_index.next _ (h1 ▸ held.wf) hi', List.filter_append]
      rw [List.filter_cons_of_neg (by simp [hk']), List.filter_nil, List.append_nil, ← h3]
  case vc7 =>
    rename_i s _ _ _ _ _ _ i hi hinv
    obtain ⟨-, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.1.n ≤ s.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact ⟨h0, h1, h3⟩
  case vc8 => exact ⟨trivial, rfl, by simp [UInt64.le_iff_toNat_le], by simp [sizes]⟩
  case vc9 =>
    rename_i rr _ _ _ _ _ _ _ _ hhas _ _ _ hn hc hinv
    obtain ⟨h0, h1, h2⟩ := hinv
    have hc' : (¬start = 0 → (start ≤ n ∧ (CArray.get events (start - 1).toNat).kind = INDEX_START_GROUP)) ∧
        start < index_last_use limit events n other ∧ size ≤ limit ∧ rr.2.2.1 ≤ limit - size := by
      simpa +zetaDelta [CStyle.CCond.isTrue, CStyle.CIndex.toNat, h0, and_assoc] using hc
    obtain ⟨hg, hlate, hsz, hfit⟩ := hc'
    have hg : start = 0 ∨ (start ≤ n ∧ (CArray.get events (start - 1).toNat).kind = INDEX_START_GROUP) := by
      by_cases h : start = 0
      · exact .inl h
      · exact .inr (hg h)
    have hsz : size ≤ (index_run (index_new limit) events n).2.limit := by rw [held.limit]; exact hsz
    have hhas' : index_has (index_run (index_new limit) events n).2 other = true := by
      simpa +zetaDelta [CStyle.CCond.isTrue, h1] using hhas
    rw [h2, h1] at hfit
    show index_has (index_put rr.2.1 key size).2 other = true
    rw [h1]
    obtain ⟨g, p⟩ := held.put_spec (room (by simpa using hn)) key size hsz
    have hst := started_of (p := fun i => (event_at events i).kind = INDEX_START_GROUP) (n := n) (s := start)
      (by rcases hg with rfl | ⟨h, -⟩ <;> simp [*]) fun h0' => by
        rcases hg with rfl | ⟨-, h⟩
        · exact absurd h0' (by simp)
        · simpa [event_at] using h
    refine held.latest_stays p hst hfit hhas' ?_
    have hlate := UInt64.lt_iff_toNat_lt.mp hlate
    rwa [index_last_use_eq] at hlate
  case vc10 =>
    rename_i hhas _ hn hc hinv
    simp +zetaDelta [CStyle.CCond.isTrue] at hhas hc
    simp [hhas] at hc

#property prop_only_storing_evicts by
  intro limit S _ events n event other
  have h := after limit events n
  simp only [prop_only_storing_evicts]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  have he := index_apply_eq ix event
  split at he
  next hk =>
    by_cases hs : event.size ≤ limit
    · simp [hk, hs]
    · rw [index_put_refused _ _ _ (h.limit ▸ hs)] at he
      simp [he, hk, hs, INDEX_PUT, INDEX_USE]
  next hk =>
    split at he
    next hu =>
      obtain ⟨u1, u2, u3, _, _⟩ := index_use_spec ix event.key h.wf h.keys
      have hd : ((index_use ix event.key).2.ents.map (·.key)).Nodup := by
        rw [u2, List.map_map]
        simpa only [Function.comp_def, used_key] using h.keys
      have h1 : index_has (index_use ix event.key).2 other = index_has ix other := by
        refine has_congr h.wf u3 other ?_
        rw [u2]
        refine ⟨fun ⟨_, hm, hk⟩ => ?_, fun ⟨a, ha, hk⟩ => ⟨_, List.mem_map_of_mem ha, (used_key ..).trans hk⟩⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        exact ⟨a, ha, (used_key ..).symm.trans hk⟩
      rw [he, index_bytes_eq _ u3, index_bytes_eq _ h.wf, index_size_eq _ _ u3 hd, index_size_eq _ _ h.wf h.keys,
        h1, u2, look_used, sizes_used, u1]
      simp [hu]
    next hu =>
      split at he
      next hg =>
        have hw : (index_start_group ix).2.Wf := h.wf
        have h1 : index_has (index_start_group ix).2 other = index_has ix other :=
          has_congr h.wf hw other Iff.rfl
        rw [he]
        simp only [h1]
        rw [index_bytes_eq _ hw, index_bytes_eq _ h.wf, index_size_eq _ _ hw h.keys,
          index_size_eq _ _ h.wf h.keys]
        have : (index_start_group ix).2.ents = ix.ents := rfl
        simp [hk, hu, this]
      next hg => simp [he, hk, hu]
