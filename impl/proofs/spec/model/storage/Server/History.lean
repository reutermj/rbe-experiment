module

public import CStyle
public import spec.model.storage.Server.History
public import impl.proofs.spec.model.storage.Server
import Std.Tactic.Do

/-! What each call of the server does to it, and what holds after any history. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-! ## One event at a time -/

/-- One server: the index, the blobs and the results. -/
abbrev server_state := storage_index × blob_map × action_map

section
variable {S : Type} [CArray S server_event]

/-- The server after `k` events. -/
def server_after (events : S) (s : server_state) : Nat → server_state
  | 0 => s
  | k + 1 =>
    let s := server_after events s k
    (Server.happen s.1 s.2.1 s.2.2 (CArray.get events k)).2

theorem server_run_eq (events : S) (ix : storage_index) (cas : blob_map) (ac : action_map) (n : uint64_t) :
    (Server.run ix cas ac events n).2 = server_after events (ix, cas, ac) n.toNat := by
  generalize h : Server.run ix cas ac events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.2.2 ≤ n ∧ (s.1, s.2.1, s.2.2.1) = server_after events (ix, cas, ac) s.2.2.2.toNat⌝
    | .inr s => ⌜(s.1, s.2.1, s.2.2.1) = server_after events (ix, cas, ac) n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ _ _ hinv
    obtain ⟨hv, h1, h2⟩ := hinv
    have hi' : s.2.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = server_after events (ix, cas, ac) (s.2.2.2 + 1).toNat
      rw [hs, server_after, ← h2]
      rfl
  case vc4 =>
    rename_i s _ _ _ _ _ _ i hi hinv
    obtain ⟨-, h1, h2⟩ := hinv
    have hi' : n ≤ s.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h2
    exact h2
  case vc5 => exact ⟨by simp [UInt64.le_iff_toNat_le], by simp [server_after]⟩

end

/-! ## What always holds -/

/-- Whether the maps have something for a key. -/
def has (s : server_state) (key : index_key) : Bool :=
  if key.is_result then action_map_has s.2.2 key.digest else blob_map_has s.2.1 key.digest

/-- What holds of the index after `k` calls, whatever was used when. -/
structure Tidy (max : UInt64) (k : Nat) (ix : storage_index) : Prop where
  wf : ix.Wf
  limit : ix.limit = max
  newest : ix.newest.toNat ≤ k
  keys : (ix.ents.map (·.key)).Nodup
  bytes : total ix.ents ≤ max.toNat
  groups : ∀ e ∈ ix.ents, e.group ≤ ix.newest
  /-- So there are never too many to count. -/
  big : ∀ e ∈ ix.ents, 256 ≤ e.size.toNat

/-- The index has the keys of what is stored, and no others. -/
structure Good (limit : UInt64) (k : Nat) (s : server_state) : Prop where
  tidy : Tidy limit k s.1
  same : ∀ key, has s key = index_has s.1 key
  /-- The empty blob is always there, so nothing stores it. -/
  real : ∀ e ∈ s.1.ents, e.key ≠ Server.blob_key (Digest.of Blob.empty)

theorem total_big {es : List index_entry} (h : ∀ e ∈ es, 256 ≤ e.size.toNat) : 256 * es.length ≤ total es := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons, total_cons]
    omega

theorem Tidy.length {limit k ix} (h : Tidy limit k ix) : ix.ents.length + 1 < 2 ^ 64 := by
  have h1 := total_big h.big
  have h2 := h.bytes
  have h3 := UInt64.toNat_lt limit
  omega

theorem Tidy.put {limit k ix} (h : Tidy limit k ix) (key : index_key) (size : UInt64) (hs : size ≤ ix.limit) :
    ∃ g, Put ix key size (index_put ix key size) g :=
  index_put_puts h.wf h.keys h.groups (h.limit ▸ h.bytes) h.length key size hs

theorem total_touched (p : index_key → Bool) (g : UInt64) (es : List index_entry) :
    total (es.map (touched p g)) = total es := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [List.map_cons, total_cons, total_cons, ih, touched_size]

theorem Tidy.touch {limit k ix p ix'} (h : Tidy limit k ix) (t : Touch p ix ix') : Tidy limit k ix' := by
  refine ⟨t.wf, t.limit.trans h.limit, t.newest ▸ h.newest, t.keys ▸ h.keys, ?_, ?_, ?_⟩
  · rw [t.ents, total_touched]; exact h.bytes
  · rw [t.ents, t.newest]
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    unfold touched; split
    · exact UInt64.le_refl _
    · exact h.groups e he
  · rw [t.ents]
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    rw [touched_size]; exact h.big e he

theorem Put.mem {ix key size r g} (h : Put ix key size r g) (e : index_entry) : e ∈ r.2.ents ↔
    (e ∈ ix.ents ∧ e.key ≠ key ∧ g ≤ e.group.toNat) ∨ e = ⟨key, size, ix.newest⟩ := by
  rw [h.ents]; simp

theorem Tidy.puts {limit k ix key size r g} (h : Tidy limit k ix) (p : Put ix key size r g)
    (hs : 256 ≤ size.toNat) : Tidy limit k r.2 := by
  refine ⟨p.wf, p.limit.trans h.limit, p.newest ▸ h.newest, ?_, h.limit ▸ p.bytes, ?_, ?_⟩
  · rw [p.ents, List.map_append, List.nodup_append]
    refine ⟨h.keys.sublist (List.filter_sublist.map _), by simp, ?_⟩
    simp only [List.mem_map, List.mem_filter]
    rintro _ ⟨e, ⟨-, he⟩, rfl⟩ b ⟨a, ha, rfl⟩
    rw [List.mem_singleton.mp ha]
    simp at he
    exact he.1
  · intro e he
    rw [p.newest]
    rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
    · exact h.groups e he
    · exact UInt64.le_refl _
  · intro e he
    rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
    · exact h.big e he
    · exact hs

theorem Tidy.next {limit k ix} (h : Tidy limit k ix) : Tidy limit (k + 1) ix :=
  { h with newest := Nat.le_succ_of_le h.newest }

theorem start_group_newest {limit k ix} (h : Tidy limit k ix) (hk : k + 1 < 2 ^ 64) :
    (ix.newest + 1).toNat = ix.newest.toNat + 1 := by
  have := h.newest
  rw [UInt64.toNat_add]; simp; omega

theorem Tidy.start_group {limit k ix} (h : Tidy limit k ix) (hk : k + 1 < 2 ^ 64) :
    Tidy limit (k + 1) (index_start_group ix).2 := by
  have hn := start_group_newest h hk
  refine ⟨h.wf, h.limit, ?_, h.keys, h.bytes, fun e he => ?_, h.big⟩
  · show (ix.newest + 1).toNat ≤ _
    have := h.newest
    omega
  · show e.group ≤ ix.newest + 1
    have := UInt64.le_iff_toNat_le.mp (h.groups e he)
    exact UInt64.le_iff_toNat_le.mpr (by omega)

theorem index_has_touch {ix ix' p} (hw : ix.Wf) (t : Touch p ix ix') (key : index_key) :
    index_has ix' key = index_has ix key := by
  have h : ∀ {a : storage_index}, (∃ e ∈ a.ents, e.key = key) ↔ key ∈ a.ents.map (·.key) := by simp
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, index_has_iff _ _ t.wf, h, h, t.keys]

theorem index_has_start_group {ix : storage_index} (hw : ix.Wf) (key : index_key) :
    index_has (index_start_group ix).2 key = index_has ix key := by
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, index_has_iff _ _ (show (index_start_group ix).2.Wf from hw)]
  rfl

/-! ## What a call does -/

/-- What one event does to a server. `stored` says what it may store, and in what size. Only a result may have been there before. -/
inductive Effect (stored : index_key → UInt64 → Prop) (s s' : server_state) : Prop
  | use (p : index_key → Bool) (touch : Touch p s.1 s'.1) (same : s'.2 = s.2)
  | put (key : index_key) (size : UInt64) (g : Nat) (big : 256 ≤ size.toNat) (put : Put s.1 key size (true, s'.1) g)
      (same : ∀ k, has s' k = index_has s'.1 k) (stores : stored key size)
      (new : index_has s.1 key = true → key.is_result = true) (real : key ≠ Server.blob_key (Digest.of Blob.empty))
  | group (eq : s' = ((index_start_group s.1).2, s.2))

theorem Good.next {limit k r s s'} (h : Good limit k s) (hk : k + 1 < 2 ^ 64) (e : Effect r s s') :
    Good limit (k + 1) s' := by
  cases e with
  | use p t same =>
    refine ⟨(h.tidy.touch t).next, fun key => ?_, ?_⟩
    · rw [index_has_touch h.tidy.wf t, ← h.same, has, has, same]
    · rw [t.ents]
      simp only [List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      rw [touched_key]; exact h.real e he
  | put key size g big p same _ _ real =>
    refine ⟨(h.tidy.puts p big).next, same, fun e he => ?_⟩
    rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
    · exact h.real e he
    · exact real
  | group eq =>
    subst eq
    exact ⟨h.tidy.start_group hk, fun key => (h.same key).trans (index_has_start_group h.tidy.wf key).symm, h.real⟩

/-- What was used is in the newest group, and so was used after all else. -/
theorem Held.touch {limit k last starts ix p ix'} (h : Held limit k last starts ix) (t : Touch p ix ix') :
    Held limit (k + 1) (fun key => if p key && index_has ix key then k + 1 else last key) starts ix' := by
  have there : ∀ e ∈ ix.ents, index_has ix e.key = true := fun e he => (index_has_iff _ _ h.wf).mpr ⟨e, he, rfl⟩
  have hg : ∀ e ∈ ix.ents, (touched p ix.newest e).group ≤ ix.newest := by
    intro e he
    unfold touched; split
    · exact UInt64.le_refl _
    · exact h.groups e he
  refine ⟨t.wf, t.limit.trans h.limit, t.newest ▸ Nat.le_succ_of_le h.newest, ?_, t.keys ▸ h.keys, ?_, ?_,
    fun key => ?_, ?_, ?_, fun s hs => Nat.le_succ_of_le (h.start_le s hs), fun s hs => ?_⟩
  · rw [t.ents, List.length_map]; exact Nat.le_succ_of_le h.length
  · rw [t.ents, total_touched]; exact h.bytes
  · rw [t.ents, t.newest]
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    exact hg e he
  · have := h.last_le key
    rcases Bool.eq_false_or_eq_true (p key && index_has ix key) with hq | hq <;>
      simp only [hq, Bool.false_eq_true, ite_true, ite_false] <;> omega
  · rw [t.ents]
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hlt
    simp only [touched_key, there a ha, there b hb, Bool.and_true]
    cases hp : p a.key
    · have := h.last_le a.key
      cases hq : p b.key
      · simp only [touched, hp, hq, Bool.false_eq_true, ite_false] at hlt ⊢
        exact h.older a ha b hb hlt
      · simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    · refine absurd (hg b hb) (UInt64.not_le.mpr ?_)
      simpa [touched, hp] using hlt
  · rw [t.ents]
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ o ho
    have ho' : ∀ e ∈ ix.ents, e.key ≠ o := fun e he => touched_key p ix.newest e ▸ ho _ ⟨e, he, rfl⟩
    have h1 : index_has ix o = false := Bool.eq_false_iff.mpr fun hh => by
      obtain ⟨e, he, hk⟩ := (index_has_iff _ _ h.wf).mp hh
      exact ho' e he hk
    have h2 := h.gone a ha o ho'
    have h3 := h.last_le o
    simp only [touched_key, h1, there a ha, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false]
    split <;> omega
  · obtain ⟨g, hg, hi⟩ := h.since s hs
    rw [t.ents, t.newest]
    refine ⟨g, hg, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    have := h.start_le s hs
    simp only [touched_key, there e he, Bool.and_true]
    cases hp : p e.key
    · simpa [touched, hp] using hi e he
    · simp [touched, hp]; omega

/-! ## Each call -/

theorem has_blob (s : server_state) (d : Digest) : has s (Server.blob_key d) = blob_map_has s.2.1 d := rfl

theorem has_result (s : server_state) (d : Digest) : has s (Server.result_key d) = action_map_has s.2.2 d := rfl

/-- What is left after evictions is what the index has, whatever was there before. -/
theorem dropped_same (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) (key : index_key) :
    has (ix, (Server.drop_evicted ix cas ac).2) key = index_has ix key := by
  obtain ⟨h1, h2⟩ := server_drop_evicted_eq ix hw cas ac
  obtain ⟨r, d⟩ := key
  cases r
  · simp only [has, blob_map_has, Bool.false_eq_true, ite_false, h1]
    show _ = index_has ix (Server.blob_key d)
    cases index_has ix (Server.blob_key d) <;> rfl
  · simp only [has, action_map_has, ite_true, h2]
    show _ = index_has ix (Server.result_key d)
    cases index_has ix (Server.result_key d) <;> rfl

/-- Something with its overhead fits, or is refused. -/
def fits (size limit : UInt64) : Prop := size.toNat + 256 ≤ limit.toNat

theorem server_put_spec {limit k ix} (h : Tidy limit k ix) (key : index_key) (size : UInt64) :
    (fits size limit ∧ 256 ≤ (size + 256).toNat ∧ ∃ g, Put ix key (size + 256) (Server.put ix key size) g) ∨
      (¬ fits size limit ∧ Server.put ix key size = (false, ix)) := by
  have hl := UInt64.toNat_lt limit
  have hz := UInt64.toNat_lt size
  have hm : (size + 256).toNat = (size.toNat + 256) % 2 ^ 64 := by
    rw [UInt64.toNat_add, show (256 : UInt64).toNat = 256 from rfl]
  by_cases hs : size + 256 < size
  · refine .inr ⟨?_, ?_⟩
    · have := UInt64.lt_iff_toNat_lt.mp hs
      unfold fits; omega
    · simp [Server.put, ENTRY_OVERHEAD, hs]
  · have h1 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hs)
    have h2 : (size + 256).toNat = size.toNat + 256 := by omega
    have h3 : Server.put ix key size = index_put ix key (size + 256) := by
      simp [Server.put, ENTRY_OVERHEAD, hs]
    rw [h3]
    by_cases hf : size + 256 ≤ ix.limit
    · refine .inl ⟨?_, by omega, h.put _ _ hf⟩
      have := UInt64.le_iff_toNat_le.mp hf
      rw [h.limit] at this
      unfold fits; omega
    · refine .inr ⟨fun hf' => hf (UInt64.le_iff_toNat_le.mpr ?_), index_put_refused _ _ _ hf⟩
      rw [h.limit, h2]; exact hf'

theorem server_FindMissingBlobs_eq (ix : storage_index) (cas : blob_map) (q : FindMissingBlobsRequest) :
    server_FindMissingBlobs ix cas q =
      (Cas.FindMissingBlobs cas q, (Server.use_blobs ix q.blob_digests q.n_blob_digests).2) := rfl

theorem server_Read_eq (ix : storage_index) (cas : blob_map) (q : ReadRequest) (x : ReadResponse) :
    server_Read ix cas q x = ((Cas.Read cas q x).1, (index_use ix (Server.blob_key q.resource)).2, (Cas.Read cas q x).2) := rfl

theorem server_Write_eq {S : Type} [CArray S WriteRequest] (ix : storage_index) (cas : blob_map) (ac : action_map)
    (rs : S) (n : uint32_t) (x : WriteResponse) :
    server_Write ix cas ac rs n x =
      let d := (CArray.get rs 0).resource
      let w := Cas.Write cas rs n default
      if w.1 ≠ RPC_OK then (w.1, ix, cas, ac, x)
      else if Cas.has cas d then (RPC_OK, (index_use ix (Server.blob_key d)).2, cas, ac, w.2.2)
      else
        let p := Server.put ix (Server.blob_key d) d.size_bytes.toUInt64
        if p.1 then (RPC_OK, p.2, (Server.drop_evicted p.2 w.2.1 ac).2.1, (Server.drop_evicted p.2 w.2.1 ac).2.2, w.2.2)
        else (RPC_RESOURCE_EXHAUSTED, p.2, cas, ac, x) := by
  by_cases h : Upload.names_blob rs n = true
  · simp only [server_Write, h]
    generalize Cas.Write cas rs n default = w
    by_cases h1 : w.1 = RPC_OK
    · by_cases h2 : Cas.has cas (CArray.get rs 0).resource = true
      · simp [h1, h2]
      · cases h3 : (Server.put ix (Server.blob_key (CArray.get rs 0).resource) (CArray.get rs 0).resource.size_bytes.toUInt64).1 <;>
          simp [h1, h2, h3, CStyle.CCast.cast]
    · simp [h1]
  · have h1 : (Cas.Write cas rs n default).1 = RPC_INVALID_ARGUMENT := by simp [Write_eq, h]
    have h2 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
    simp [server_Write, h, h1, h2]

/-- What `GetActionResult` uses, if it gives `r` for the action `d`. -/
def needs (cas : blob_map) (d : Digest) (r : ActionResult) (key : index_key) : Bool :=
  decide (key = Server.result_key d) || (r.has_stdout_digest && decide (key = Server.blob_key r.stdout_digest)) ||
    (r.has_stderr_digest && decide (key = Server.blob_key r.stderr_digest)) ||
    blob_in r.output_files r.n_output_files.toNat key ||
    (blob_in r.output_directories r.n_output_directories.toNat key ||
      tree_file_in cas r.output_directories r.n_output_directories.toNat key)

theorem Touch.nodup {p ix ix'} (h : Touch p ix ix') (hd : (ix.ents.map (·.key)).Nodup) :
    (ix'.ents.map (·.key)).Nodup := h.keys ▸ hd

theorem server_GetActionResult_eq {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup)
    (cas : blob_map) (ac : action_map) (q : GetActionResultRequest) (x : ActionResult) :
    let g := ActionCache.GetActionResult ac cas q x
    ∃ ix', server_GetActionResult ix cas ac q x = (g.1, ix', g.2) ∧
      Touch (fun key => decide (g.1 = RPC_OK) && needs cas q.action_digest g.2 key) ix ix' := by
  have h2 : RPC_NOT_FOUND ≠ RPC_OK := by decide
  have refused : ActionCache.GetActionResult ac cas q x = (RPC_NOT_FOUND, x) →
      (ActionCache.GetActionResult ac cas q default).1 = RPC_NOT_FOUND →
      ∃ ix', server_GetActionResult ix cas ac q x = (RPC_NOT_FOUND, ix', x) ∧ Touch (fun _ => false) ix ix' := by
    intro _ h
    exact ⟨ix, by simp [server_GetActionResult, h, h2], Touch.none hw⟩
  have found : ∀ r, ActionCache.GetActionResult ac cas q default = (RPC_OK, r) →
      ∃ ix', server_GetActionResult ix cas ac q x = (RPC_OK, ix', r) ∧ Touch (needs cas q.action_digest r) ix ix' := by
    intro r h
    have t1 := index_use_touch hw hd (Server.result_key q.action_digest)
    have t2 : ∃ i, i = (if r.has_stdout_digest then
        (index_use (index_use ix (Server.result_key q.action_digest)).2 (Server.blob_key r.stdout_digest)).2
        else (index_use ix (Server.result_key q.action_digest)).2) ∧
        Touch (fun key => decide (key = Server.result_key q.action_digest) ||
          (r.has_stdout_digest && decide (key = Server.blob_key r.stdout_digest))) ix i := by
      refine ⟨_, rfl, ?_⟩
      cases r.has_stdout_digest
      · exact t1.of_eq (funext fun _ => by simp)
      · exact (t1.and (index_use_touch t1.wf (t1.nodup hd) _)).of_eq (funext fun _ => by simp)
    obtain ⟨i2, e2, t2⟩ := t2
    have t3 : ∃ i, i = (if r.has_stderr_digest then (index_use i2 (Server.blob_key r.stderr_digest)).2 else i2) ∧
        Touch (fun key => decide (key = Server.result_key q.action_digest) ||
          (r.has_stdout_digest && decide (key = Server.blob_key r.stdout_digest)) ||
          (r.has_stderr_digest && decide (key = Server.blob_key r.stderr_digest))) ix i := by
      refine ⟨_, rfl, ?_⟩
      cases r.has_stderr_digest
      · exact t2.of_eq (funext fun _ => by simp)
      · exact (t2.and (index_use_touch t2.wf (t2.nodup hd) _)).of_eq (funext fun _ => by simp)
    obtain ⟨i3, e3, t3⟩ := t3
    have t4 := t3.and (server_use_blobs_touch t3.wf (t3.nodup hd) r.output_files r.n_output_files)
    have t5 := t4.and (server_use_trees_touch t4.wf (t4.nodup hd) cas r.output_directories r.n_output_directories)
    refine ⟨_, ?_, t5⟩
    rw [e3, e2]
    cases h3 : r.has_stdout_digest <;> cases h4 : r.has_stderr_digest <;>
      simp [server_GetActionResult, h, h3, h4]
  rw [GetActionResult_eq] at refused
  simp only [GetActionResult_eq] at refused found ⊢
  cases hf : ac.find q.action_digest with
  | none => simpa [hf, h2] using refused
  | some r =>
    cases hr : ActionResult.is_complete cas r
    · simpa [hf, hr, h2] using refused
    · simpa [hf, hr] using found

theorem server_UpdateActionResult_eq (ix : storage_index) (cas : blob_map) (ac : action_map)
    (q : UpdateActionResultRequest) (size : UInt64) (x : ActionResult) :
    server_UpdateActionResult ix cas ac q size x =
      let p := Server.put ix (Server.result_key q.action_digest) size
      let a := action_map_put ac q.action_digest q.action_result
      if p.1 then (RPC_OK, p.2, (Server.drop_evicted p.2 cas a).2.1, (Server.drop_evicted p.2 cas a).2.2, q.action_result)
      else (RPC_RESOURCE_EXHAUSTED, p.2, cas, ac, x) := by
  simp only [server_UpdateActionResult, UpdateActionResult_eq]
  cases (Server.put ix (Server.result_key q.action_digest) size).1 <;> simp

/-! ## Any call -/

/-- An upload of `d` may store it, with what it takes besides its data. -/
def stores (key : index_key) (size limit : UInt64) (key' : index_key) (size' : UInt64) : Prop :=
  key' = key ∧ size' = size + 256 ∧ fits size limit

/-- What an event may store. -/
def event_stores (limit : UInt64) (e : server_event) (key : index_key) (size : UInt64) : Prop :=
  (e.kind = SERVER_WRITE ∧
    let d := (CArray.get e.writes 0).resource
    stores (Server.blob_key d) d.size_bytes.toUInt64 limit key size) ∨
  (e.kind = SERVER_UPDATE_RESULT ∧ stores (Server.result_key e.update_result.action_digest) e.result_size limit key size)

theorem server_apply_eq (s : server_state) (e : server_event) : (Server.happen s.1 s.2.1 s.2.2 e).2 =
    if e.kind = SERVER_FIND_MISSING then ((server_FindMissingBlobs s.1 s.2.1 e.find_missing).2, s.2)
    else if e.kind = SERVER_READ then ((server_Read s.1 s.2.1 e.read default).2.1, s.2)
    else if e.kind = SERVER_WRITE then
      let r := (server_Write s.1 s.2.1 s.2.2 e.writes e.n_writes default).2
      (r.1, r.2.1, r.2.2.1)
    else if e.kind = SERVER_GET_RESULT then
      ((server_GetActionResult s.1 s.2.1 s.2.2 e.get_result default).2.1, s.2)
    else if e.kind = SERVER_UPDATE_RESULT then
      let r := (server_UpdateActionResult s.1 s.2.1 s.2.2 e.update_result e.result_size default).2
      (r.1, r.2.1, r.2.2.1)
    else if e.kind = SERVER_START_GROUP then ((index_start_group s.1).2, s.2)
    else s := by
  simp only [Server.happen, beq_iff_eq]
  repeat' split
  all_goals rfl

/-- What `Write` does to the server. -/
theorem server_Write_effect {S : Type} [CArray S WriteRequest] {limit k s} (h : Good limit k s) (rs : S) (n : uint32_t)
    (x : WriteResponse) :
    let r := server_Write s.1 s.2.1 s.2.2 rs n x
    let d := (CArray.get rs 0).resource
    Effect (stores (Server.blob_key d) d.size_bytes.toUInt64 limit) s (r.2.1, r.2.2.1, r.2.2.2.1) := by
  have nothing : ∀ {r}, Effect r s (s.1, s.2.1, s.2.2) := .use _ (Touch.none h.tidy.wf) rfl
  simp only [server_Write_eq]
  split
  · exact nothing
  · split
    · exact .use _ (index_use_touch h.tidy.wf h.tidy.keys _) rfl
    · rename_i h1 h2
      rcases server_put_spec h.tidy (Server.blob_key (CArray.get rs 0).resource)
        (CArray.get rs 0).resource.size_bytes.toUInt64 with ⟨hf, hb, g, p⟩ | ⟨-, hp⟩
      · rw [ite_eq_left p.ok]
        refine .put _ _ g hb ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩ (dropped_same _ p.wf _ _)
          ⟨rfl, rfl, hf⟩ (fun hh => ?_) fun he => ?_
        · rw [← h.same, has_blob] at hh
          simp [Cas.has, hh] at h2
        · rw [show (CArray.get rs 0).resource = Digest.of Blob.empty from congrArg index_key.digest he] at h2
          simp [cas_has_eq, stored] at h2
      · rw [hp]; exact nothing

theorem server_UpdateActionResult_effect {limit k s} (h : Good limit k s) (q : UpdateActionResultRequest)
    (size : UInt64) (x : ActionResult) :
    let r := server_UpdateActionResult s.1 s.2.1 s.2.2 q size x
    Effect (stores (Server.result_key q.action_digest) size limit) s (r.2.1, r.2.2.1, r.2.2.2.1) := by
  simp only [server_UpdateActionResult_eq]
  rcases server_put_spec h.tidy (Server.result_key q.action_digest) size with ⟨hf, hb, g, p⟩ | ⟨-, hp⟩
  · rw [ite_eq_left p.ok]
    exact .put _ _ g hb ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩ (dropped_same _ p.wf _ _)
      ⟨rfl, rfl, hf⟩ (fun _ => rfl) fun he => by cases he
  · rw [hp]; exact .use _ (Touch.none h.tidy.wf) rfl

theorem Effect.weaken {r r' : index_key → UInt64 → Prop} {s s'} (h : Effect r s s') (hr : ∀ k n, r k n → r' k n) :
    Effect r' s s' := by
  cases h with
  | use p t same => exact .use p t same
  | put key size g big p same st new real => exact .put key size g big p same (hr _ _ st) new real
  | group eq => exact .group eq

theorem server_apply_effect {limit k s} (h : Good limit k s) (e : server_event) :
    Effect (event_stores limit e) s (Server.happen s.1 s.2.1 s.2.2 e).2 := by
  rw [server_apply_eq]
  split
  · exact .use _ (server_use_blobs_touch h.tidy.wf h.tidy.keys _ _) rfl
  split
  · exact .use _ (index_use_touch h.tidy.wf h.tidy.keys _) rfl
  split
  · rename_i hk
    exact (server_Write_effect h _ _ _).weaken fun _ _ hr => .inl ⟨hk, hr⟩
  split
  · obtain ⟨ix', h1, h2⟩ := server_GetActionResult_eq h.tidy.wf h.tidy.keys s.2.1 s.2.2 e.get_result default
    rw [h1]
    exact .use _ h2 rfl
  split
  · rename_i hk
    exact (server_UpdateActionResult_effect h _ _ _).weaken fun _ _ hr => .inr ⟨hk, hr⟩
  split
  · exact .group rfl
  · exact .use _ (Touch.none h.tidy.wf) rfl

/-- The maps have what the index has. -/
theorem Effect.same {limit k r s s'} (h : Good limit k s) (e : Effect r s s') (key : index_key) :
    has s' key = index_has s'.1 key := by
  cases e with
  | use p t same => rw [index_has_touch h.tidy.wf t, ← h.same, has, has, same]
  | put _ _ _ _ _ same => exact same key
  | group eq => subst eq; exact (h.same key).trans (index_has_start_group h.tidy.wf key).symm

theorem Good.start (limit : UInt64) : Good limit 0 (index_new limit, Cas.new, ActionCache.new) := by
  have h : (index_new limit).ents = [] := rfl
  have hw : (index_new limit).Wf := Nat.zero_le _
  refine ⟨⟨hw, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_⟩, fun key => ?_, ?_⟩
  all_goals simp [h]
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, h]
  cases hr : key.is_result <;>
    simp [has, hr, action_map_has, blob_map_has, Cas.new, ActionCache.new, blob_map_empty, action_map_empty, default]

theorem good_after {S : Type} [CArray S server_event] (limit : UInt64) (events : S) (k : Nat) (hk : k < 2 ^ 64) :
    Good limit k (server_after events (index_new limit, Cas.new, ActionCache.new) k) := by
  induction k with
  | zero => exact Good.start limit
  | succ k ih => exact (ih (by omega)).next hk (server_apply_effect (ih (by omega)) _)

theorem good_run {S : Type} [CArray S server_event] (limit : UInt64) (events : S) (n : uint64_t) :
    Good limit n.toNat (Server.run (index_new limit) Cas.new ActionCache.new events n).2 := by
  rw [server_run_eq]
  exact good_after limit events _ (UInt64.toNat_lt n)
