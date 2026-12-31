module

public import CStyle
public import server.Eviction
public import model.storage.History.Proofs
import Std.Tactic.Do

/-! Proofs of the properties in `server.Eviction`. -/

open CStyle.Ext.Api Std.Do
set_option linter.deprecated.syntax false

public section

section
variable {S : Type} [CArray S index_event]

theorem after (limit : uint64_t) (events : S) (n : uint64_t) :
    Held limit n.toNat (fun key => used_after limit events key n.toNat) (started_after events n.toNat)
      (index_run (index_new limit) events n).2 := by
  rw [index_run_eq]
  exact inv_after limit events _ (UInt64.toNat_lt n)

theorem last_use_lt (limit : uint64_t) (events : S) (n : uint64_t) (a b : index_key) :
    index_last_use limit events n a < index_last_use limit events n b ↔
      used_after limit events a n.toNat < used_after limit events b n.toNat := by
  rw [UInt64.lt_iff_toNat_lt, index_last_use_eq, index_last_use_eq]

theorem room {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) : n.toNat + 1 < 2 ^ 64 := by
  have h1 := UInt64.toNat_lt n
  have h2 : n.toNat ≠ 18446744073709551615 := fun h => hn (UInt64.toNat_inj.mp h)
  omega

theorem next_toNat {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) : (n + 1).toNat = n.toNat + 1 := by
  have h1 := UInt64.toNat_lt n
  have h2 : n.toNat ≠ 18446744073709551615 := fun h => hn (UInt64.toNat_inj.mp h)
  rw [UInt64.toNat_add]
  simp
  omega

theorem run_next (ix : storage_index) (events : S) {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) :
    (index_run ix events (n + 1)).2 =
      (index_apply (index_run ix events n).2 (CArray.get events n.toNat)).2 := by
  rw [index_run_eq, index_run_eq, next_toNat hn, index_after, event_at_toNat]

end

theorem has_congr {ix ix' : storage_index} (hw : ix.Wf) (hw' : ix'.Wf) (key : index_key)
    (h : (∃ e ∈ ix'.ents, e.key = key) ↔ ∃ e ∈ ix.ents, e.key = key) : index_has ix' key = index_has ix key := by
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, index_has_iff _ _ hw', h]

/-- The next entry of a loop over them fits the limit too. -/
theorem next_total {limit : UInt64} {k last start} {ix : storage_index} (h : Held limit k last start ix) {i : UInt64}
    (hi : i < ix.n) :
    total (ix.entries.toList.take i.toNat) + ix.entries[i.toNat]!.size.toNat ≤ limit.toNat := by
  have h1 := ix.next h.wf hi
  have h2 : ix.entries.toList.take (i.toNat + 1) = ix.ents.take (i.toNat + 1) := by
    have := UInt64.lt_iff_toNat_lt.mp hi
    rw [storage_index.ents, List.take_take, Nat.min_eq_left (by omega)]
  have h3 : total (ix.ents.take (i.toNat + 1)) + total (ix.ents.drop (i.toNat + 1)) = total ix.ents := by
    rw [← total_append, List.take_append_drop]
  have h4 := h.bytes
  rw [← h2, h1, total_append] at h3
  simp only [total_cons, total_nil] at h3
  omega

#property prop_memory_stays_within_the_limit by
  intro limit S _ events n
  have held := after limit events n
  generalize h : prop_memory_stays_within_the_limit limit events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up ((index_run (index_new limit) events n).2.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.2 ≤ (index_run (index_new limit) events n).2.n ∧
        s.2.1 = sizes ((index_run (index_new limit) events n).2.entries.toList.take s.2.2.toNat)⌝
    | .inr s => ⌜s.1 = none ∧ s.2.1 = sizes (index_run (index_new limit) events n).2.ents⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ hc hinv
    exfalso
    revert held hinv hi hc
    simp +zetaDelta only [decide_eq_true_eq]
    generalize (index_run (index_new limit) events n).2 = ix
    intro held hi hc hinv
    obtain ⟨-, -, h2, h3⟩ := hinv
    have h1 := next_total held hi
    have h4 := sizes_total (limit := limit) (es := ix.entries.toList.take s.2.2.toNat) (by omega)
    rw [← h3] at h4
    have h5 := UInt64.lt_iff_toNat_lt.mp hc
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at h5
    have h6 : ix.entries[s.2.2.toNat]!.size.toNat ≤ limit.toNat - s.2.1.toNat := by omega
    exact absurd h5 (Nat.not_lt.mpr h6)
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hinv
    obtain ⟨hv, -, h2, h3⟩ := hinv
    have hi' : s.2.2 < (index_run (index_new limit) events n).2.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show s.2.1 + _ = sizes (List.take (s.2.2 + 1).toNat _)
      rw [hs, storage_index.next _ held.wf hi', sizes_append, h3]
      rfl
  case vc5 =>
    rename_i s _ _ _ i hi hinv
    obtain ⟨-, -, h2, h3⟩ := hinv
    have hi' : (index_run (index_new limit) events n).2.n ≤ s.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact ⟨trivial, h3⟩
  case vc6 => exact ⟨trivial, by simp [UInt64.le_iff_toNat_le], by simp [sizes]⟩
  case vc7 =>
    rename_i hx hinv
    simp [hinv.1] at hx
  case vc8 =>
    rename_i hx hinv
    rw [hinv.2]
    exact beq_iff_eq.mpr (index_bytes_eq _ held.wf)

#property prop_each_key_has_one_entry by
  intro limit S _ events n i j
  have h := after limit events n
  simp only [prop_each_key_has_one_entry]
  generalize (index_run (index_new limit) events n).2 = ix at h ⊢
  by_cases hi : i < j
  · by_cases hj : j < ix.n
    · have h1 := UInt64.lt_iff_toNat_lt.mp hi
      have h2 := UInt64.lt_iff_toNat_lt.mp hj
      have hlen := ix.length_ents h.wf
      have at' (k : Nat) (hk : k < ix.n.toNat) : (ix.ents.map (·.key))[k]'(by simp; omega) = ix.entries[k]!.key := by
        have hs : k < ix.entries.size := Nat.lt_of_lt_of_le hk h.wf
        simp [storage_index.ents, getElem!_pos ix.entries k hs]
      have hne : ix.entries[i.toNat]!.key ≠ ix.entries[j.toNat]!.key := by
        rw [← at' _ (by omega), ← at' _ h2]
        exact fun he => absurd ((List.Nodup.getElem_inj_iff h.keys).mp he) (by omega)
      simp [hne, index_key_equal_eq]
    · simp [UInt64.not_lt.mp hj]
  · simp [UInt64.not_lt.mp hi]

#property prop_put_succeeds_if_it_can_fit by
  intro limit S _ events n key size
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_put_succeeds_if_it_can_fit, hn]
  have h := after limit events n
  simp only [prop_put_succeeds_if_it_can_fit, hn]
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
  simp only [prop_nothing_is_evicted_while_it_fits, hn, index_key_equal_eq]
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
  simp only [prop_storing_only_evicts_others, hn, index_key_equal_eq]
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
    cases h1 : index_has ix other <;> simp [hn, h1]

theorem latest_stays {limit : UInt64} {k start : Nat} {last : index_key → Nat} {ix : storage_index}
    (h : Held limit k last start ix) (hk : k + 1 < 2 ^ 64) {key other : index_key} {size : UInt64}
    (hs : size ≤ limit)
    (hfit : sizes (ix.ents.filter fun e => e.key != key && decide (start < last e.key)) ≤ limit - size)
    (hhas : index_has ix other = true) (hlate : start < last other) :
    index_has (index_put ix key size).2 other = true := by
  rw [← h.limit] at hs hfit
  obtain ⟨g, p⟩ := h.put_spec hk key size hs
  rw [index_has_iff _ _ p.wf, p.ents]
  by_cases hko : key = other
  · exact ⟨⟨key, size, ix.newest⟩, by simp, hko⟩
  obtain ⟨e, he, rfl⟩ := (index_has_iff _ _ h.wf).mp hhas
  have hnew : e.group = ix.newest := (h.fresh e he).mp hlate
  refine ⟨e, ?_, rfl⟩
  suffices hg : g ≤ e.group.toNat by simp [he, hg, Ne.symm hko]
  refine Nat.not_lt.mp fun hlt => ?_
  -- Else what is left of the newest group would not fit, though all of it does.
  refine p.least e.group.toNat ⟨e, by simp [he, Ne.symm hko], Nat.le_refl _, hlt⟩ ?_
  have hsub : ((ix.ents.filter fun e => e.key != key).filter fun x => decide (e.group.toNat ≤ x.group.toNat)) =
      ix.ents.filter fun e => e.key != key && decide (start < last e.key) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    have h1 := h.fresh x hx
    have h2 := UInt64.le_iff_toNat_le.mp (h.groups x hx)
    have h3 : e.group.toNat ≤ x.group.toNat ↔ start < last x.key := by
      rw [h1, hnew, ← UInt64.toNat_inj]
      omega
    rw [Bool.and_comm]
    simp [h3]
  rw [hsub]
  exact hfit

#property prop_the_latest_used_stay by
  intro limit S _ events n key size other
  have held := after limit events n
  generalize h : prop_the_latest_used_stay limit events n key size other = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ n ∧ s.1.toNat = started_after events s.2.toNat⌝
    | .inr s => ⌜s.1.toNat = started_after events n.toNat⌝
  | inv3 => fun s => ULift.up ((index_run (index_new limit) events n).2.n.toNat - s.2.2.2.toNat)
  | inv4 => ⇓ r => match r with
    | .inl s => ⌜s.1 = events ∧ s.2.1 = (index_run (index_new limit) events n).2 ∧ s.2.2.2 ≤ s.2.1.n ∧
        s.2.2.1 = sizes ((s.2.1.entries.toList.take s.2.2.2.toNat).filter fun e =>
          e.key != key && decide (started_after events n.toNat < used_after limit events e.key n.toNat))⌝
    | .inr s => ⌜s.1 = events ∧ s.2.1 = (index_run (index_new limit) events n).2 ∧
        s.2.2.1 = sizes (s.2.1.ents.filter fun e =>
          e.key != key && decide (started_after events n.toNat < used_after limit events e.key n.toNat))⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, h2, h3⟩ := hinv
    have hi' : s.2 < n := by simpa +zetaDelta using hi
    have hc' : (event_at events s.2.toNat).kind = INDEX_START_GROUP := by simpa +zetaDelta [event_at] using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (s.2 + 1).toNat = started_after events (s.2 + 1).toNat
      rw [hs, started_after, ite_eq_left hc']
  case vc2 =>
    rename_i s _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, h2, h3⟩ := hinv
    have hi' : s.2 < n := by simpa +zetaDelta using hi
    have hc' : (event_at events s.2.toNat).kind ≠ INDEX_START_GROUP := by simpa +zetaDelta [event_at] using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show s.1.toNat = started_after events (s.2 + 1).toNat
      rw [hs, started_after, ite_eq_right hc', h3]
  case vc5 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h2, h3⟩ := hinv
    have hi' : n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact h3
  case vc6 => exact ⟨by simp [UInt64.le_iff_toNat_le], rfl⟩
  case vc7 | vc8 =>
    rename_i r _ hst s _ _ _ _ _ _ i hi _ _ _ _ _ hk _ _ _ hc hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < s.2.1.n := by simpa +zetaDelta using hi
    have hk' : s.2.1.entries[s.2.2.2.toNat]!.key ≠ key := by simpa +zetaDelta [index_key_equal_eq] using hk
    have hc' := hc
    simp +zetaDelta only [gt_iff_lt, h0, UInt64.lt_iff_toNat_lt, index_last_use_eq, hst] at hc'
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
  case vc10 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ hk _ _ hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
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
  case vc13 =>
    rename_i s _ _ _ _ _ _ i hi hinv
    obtain ⟨-, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.1.n ≤ s.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact ⟨h0, h1, h3⟩
  case vc14 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], by simp [sizes]⟩
  case vc15 =>
    rename_i hn r1 _ hst s _ _ _ _ _ hfit _ _ hhas _ _ hlate hinv
    obtain ⟨h0, h1, h2⟩ := hinv
    simp +zetaDelta only [h0, h1, h2, decide_eq_true_eq, Bool.or_eq_true, not_or, gt_iff_lt, UInt64.not_lt, Bool.not_not] at hfit hhas hlate ⊢
    refine latest_stays held (room (by simpa using hn)) hfit.1 hfit.2 (by simpa using hhas) ?_
    have hlate : ¬ index_last_use limit events n other ≤ r1.1 := by simpa using hlate
    have hlate := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hlate)
    rwa [index_last_use_eq, hst] at hlate
  case vc16 =>
    rename_i h1 h2 _
    exact absurd h2 (by simpa using h1)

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
      obtain ⟨u1, u2, u3, u4, u5⟩ := index_use_spec ix event.key h.wf h.keys
      have hd : ((index_use ix event.key).2.ents.map (·.key)).Nodup := by
        rw [u2, List.map_map]
        simpa only [Function.comp_def, used_key] using h.keys
      have h1 : index_has (index_use ix event.key).2 other = index_has ix other := by
        refine has_congr h.wf u3 other ?_
        rw [u2]
        simp [used_key]
      rw [he, index_bytes_eq _ u3, index_bytes_eq _ h.wf, index_size_eq _ _ u3 hd, index_size_eq _ _ h.wf h.keys,
        h1, u2, look_used, sizes_used, u1]
      simp [hk, hu]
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

#property prop_a_new_index_is_empty by
  intro limit key
  have h := Held.start limit
  have he : (index_new limit).ents = [] := rfl
  have h1 : index_has (index_new limit) key = false :=
    Bool.eq_false_iff.mpr fun h' => by simpa [he] using (index_has_iff _ _ h.wf).mp h'
  simp [prop_a_new_index_is_empty, h1, index_size_eq _ _ h.wf h.keys, index_bytes_eq _ h.wf, he, look, sizes]

#property prop_index_key_equal_checks_both by
  intro a b
  by_cases h : a.is_result = b.is_result <;> simp [prop_index_key_equal_checks_both, index_key_equal, h]

#pins index_key_equal from prop_index_key_equal_checks_both by
  intro g h a b
  have h := h a b
  by_cases hr : a.is_result = b.is_result <;>
    simpa [prop_index_key_equal_checks_both, index_key_equal, hr] using h

theorem less_one {n : uint64_t} (h : n ≠ 0) : n.toNat = (n - 1).toNat + 1 := by
  have h1 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp; omega

#property prop_index_has_looks_at_every_entry by
  intro ix key
  by_cases h : ix.n = 0
  · simp [prop_index_has_looks_at_every_entry, h, index_has_to, hasTo]
  · have h1 : index_has ix key = (index_has (ix.modify_n (· - 1)) key || decide (ix.entries[(ix.n - 1).toNat]!.key = key)) := by
      rw [index_has_to, index_has_to, less_one h]; rfl
    simp only [prop_index_has_looks_at_every_entry, h1, index_key_equal_eq]
    cases index_has (ix.modify_n (· - 1)) key <;> simp [h]

/-- To show something of every index, it is enough to show it of an empty one, and of one with a last
entry if it holds without that. -/
theorem by_entries {P : storage_index → Prop} (h0 : ∀ ix, ix.n = 0 → P ix)
    (hs : ∀ ix, ix.n ≠ 0 → P (ix.modify_n (· - 1)) → P ix) (ix : storage_index) : P ix := by
  generalize hk : ix.n.toNat = k
  induction k generalizing ix with
  | zero => exact h0 ix (UInt64.toNat_inj.mp hk)
  | succ k ih =>
    have hn : ix.n ≠ 0 := fun h => by rw [h] at hk; simp at hk
    refine hs ix hn (ih _ ?_)
    have := less_one hn
    show (ix.n - 1).toNat = k
    omega

#pins index_has from prop_index_has_looks_at_every_entry by
  intro g h ix key
  revert ix
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix key
    have h2 := prop_index_has_looks_at_every_entry.holds ix key
    simp only [prop_index_has_looks_at_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix key
    have h2 := prop_index_has_looks_at_every_entry.holds ix key
    simp only [prop_index_has_looks_at_every_entry, hn, ih] at h1 h2
    cases h3 : index_has (ix.modify_n (· - 1)) key <;> simp [h3, hn] at h1 h2 <;> rw [h1, h2]

#property prop_index_size_looks_at_every_entry by
  intro ix key
  by_cases h : ix.n = 0
  · simp [prop_index_size_looks_at_every_entry, h, index_size_to, sizeTo]
  · have h1 : index_size ix key = if index_has (ix.modify_n (· - 1)) key then index_size (ix.modify_n (· - 1)) key
        else if ix.entries[(ix.n - 1).toNat]!.key = key then ix.entries[(ix.n - 1).toNat]!.size else 0 := by
      rw [index_size_to, index_size_to, index_has_to, less_one h]; rfl
    simp only [prop_index_size_looks_at_every_entry, h, h1, index_key_equal_eq]
    split <;> simp_all

#pins index_size from prop_index_size_looks_at_every_entry by
  intro g h ix key
  revert ix
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix key
    have h2 := prop_index_size_looks_at_every_entry.holds ix key
    simp only [prop_index_size_looks_at_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix key
    have h2 := prop_index_size_looks_at_every_entry.holds ix key
    simp only [prop_index_size_looks_at_every_entry, hn, ih] at h1 h2
    cases h3 : index_has (ix.modify_n (· - 1)) key <;> simp_all

#property prop_index_bytes_adds_every_entry by
  intro ix
  by_cases h : ix.n = 0
  · simp [prop_index_bytes_adds_every_entry, h, index_bytes_to, bytesTo]
  · have h1 : index_bytes ix = index_bytes (ix.modify_n (· - 1)) + ix.entries[(ix.n - 1).toNat]!.size := by
      rw [index_bytes_to, index_bytes_to, less_one h]; rfl
    simp [prop_index_bytes_adds_every_entry, h, h1]

#pins index_bytes from prop_index_bytes_adds_every_entry by
  intro g h
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix
    have h2 := prop_index_bytes_adds_every_entry.holds ix
    simp only [prop_index_bytes_adds_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix
    have h2 := prop_index_bytes_adds_every_entry.holds ix
    simp only [prop_index_bytes_adds_every_entry, hn, ih] at h1 h2
    simp_all

#property prop_index_apply_makes_the_call by
  intro limit S _ events n event T _ later m key
  simp only [prop_index_apply_makes_the_call]
  generalize (index_run (index_new limit) events n).2 = ix
  rw [index_apply_eq]
  by_cases h1 : event.kind = INDEX_PUT
  · simp [h1]
  by_cases h2 : event.kind = INDEX_USE
  · simp [h1, h2]
  by_cases h3 : event.kind = INDEX_START_GROUP
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

#property prop_index_histories_apply_every_event by
  intro limit S _ events n T _ later m key
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_index_histories_apply_every_event, hn]
  · simp [prop_index_histories_apply_every_event, hn, run_next _ events hn]

#property prop_index_last_use_is_the_last by
  intro limit S _ events n key
  have h0 : index_last_use limit events 0 key = 0 :=
    UInt64.toNat_inj.mp (by rw [index_last_use_eq]; rfl)
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_index_last_use_is_the_last, h0, hn]
  · have h1 : index_last_use limit events (n + 1) key =
        if (index_apply (index_run (index_new limit) events n).2 (CArray.get events n.toNat)).1 = true ∧
          (CArray.get events n.toNat).key = key then n + 1 else index_last_use limit events n key := by
      apply UInt64.toNat_inj.mp
      rw [index_last_use_eq, next_toNat hn, used_after, ← index_run_eq, event_at_toNat]
      split
      · exact (next_toNat hn).symm
      · exact (index_last_use_eq _ _ _ _).symm
    simp only [prop_index_last_use_is_the_last, h0, h1, index_key_equal_eq]
    generalize index_apply _ _ = r
    by_cases hr : r.1 = true <;>
      by_cases hk : (CArray.get events n.toNat).key = key <;> simp [hn, hr, hk]

#witness witness_the_least_recently_used_is_evicted

#witness witness_the_latest_used_stay

#witness witness_replacing_evicts_no_latest
