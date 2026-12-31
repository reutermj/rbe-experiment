module

public import CStyle
public import model.storage.Server.History
public import model.storage.Server.Proofs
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
    (server_apply s.1 s.2.1 s.2.2 (CArray.get events k)).2

theorem server_run_eq (events : S) (ix : storage_index) (cas : blob_map) (ac : action_map) (n : uint64_t) :
    (server_run ix cas ac events n).2 = server_after events (ix, cas, ac) n.toNat := by
  generalize h : server_run ix cas ac events n = r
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

/-- What one event does to a server. `stored` says what it may store, and in what size. Only a result may have been
there before. -/
inductive Effect (stored : index_key → UInt64 → Prop) (s s' : server_state) : Prop
  | use (p : index_key → Bool) (touch : Touch p s.1 s'.1) (same : s'.2 = s.2)
  | put (key : index_key) (size : UInt64) (g : Nat) (big : 256 ≤ size.toNat) (put : Put s.1 key size (true, s'.1) g)
      (same : ∀ k, has s' k = index_has s'.1 k) (stores : stored key size)
      (new : index_has s.1 key = true → key.is_result = true)
  | group (eq : s' = ((index_start_group s.1).2, s.2))

theorem Good.next {limit k r s s'} (h : Good limit k s) (hk : k + 1 < 2 ^ 64) (e : Effect r s s') :
    Good limit (k + 1) s' := by
  cases e with
  | use p t same =>
    refine ⟨(h.tidy.touch t).next, fun key => ?_⟩
    rw [index_has_touch h.tidy.wf t, ← h.same, has, has, same]
  | put key size g big p same _ _ => exact ⟨(h.tidy.puts p big).next, same⟩
  | group eq => subst eq; exact ⟨h.tidy.start_group hk, fun key => (h.same key).trans (index_has_start_group h.tidy.wf key).symm⟩

/-- Entries are in the newest group if `p` accepts their key, and older if not. -/
def Fresh (p : index_key → Bool) (ix : storage_index) : Prop :=
  ∀ e ∈ ix.ents, if p e.key then e.group = ix.newest else e.group < ix.newest

theorem Fresh.start {limit k ix} (h : Tidy limit k ix) (hk : k + 1 < 2 ^ 64) :
    Fresh (fun _ => false) (index_start_group ix).2 := by
  intro e he
  show e.group < ix.newest + 1
  have h1 := UInt64.le_iff_toNat_le.mp (h.groups e he)
  have h2 := start_group_newest h hk
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

theorem Fresh.touch {p q ix ix'} (h : Fresh p ix) (t : Touch q ix ix') : Fresh (fun k => p k || q k) ix' := by
  intro e he
  rw [t.ents, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  have := h a ha
  rw [touched_key, t.newest]
  by_cases hq : q a.key = true
  · simp [touched, hq]
  · simpa [touched, hq] using this

theorem Fresh.puts {p ix key size r g} (h : Fresh p ix) (q : Put ix key size r g) :
    Fresh (fun k => p k || decide (k = key)) r.2 := by
  intro e he
  rw [q.newest]
  rcases (q.mem e).mp he with ⟨he, hk, -⟩ | rfl
  · simpa [hk] using h e he
  · simp

/-- What the newest group has outlives the rest, unless the event stores that again. -/
theorem Effect.keeps {limit k r s s' p used other} (h : Good limit k s) (hf : Fresh p s.1) (e : Effect r s s')
    (hu : p used = true) (ho : p other = false) (hr : ∀ size, r other size → other.is_result = false) (h1 : has s used = true) (h2 : has s other = true)
    (h3 : has s' other = true) : has s' used = true := by
  cases e with
  | use q t same => rw [has, same]; exact h1
  | group eq => subst eq; exact h1
  | put key size g big q same st new =>
    rw [same, index_has_iff _ _ q.wf] at h3 ⊢
    rw [h.same] at h2
    rw [h.same, index_has_iff _ _ h.tidy.wf] at h1
    by_cases hk : key = used
    · exact ⟨⟨key, size, s.1.newest⟩, (q.mem _).mpr (.inr rfl), hk⟩
    · obtain ⟨a, ha, rfl⟩ := h1
      obtain ⟨b, hb, rfl⟩ := h3
      refine ⟨a, (q.mem _).mpr (.inl ⟨ha, Ne.symm hk, ?_⟩), rfl⟩
      rcases (q.mem b).mp hb with ⟨hb, -, hg⟩ | rfl
      · have g1 := hf a ha
        have g2 := hf b hb
        simp only [hu, ho, ite_true, Bool.false_eq_true, ite_false] at g1 g2
        have := UInt64.lt_iff_toNat_lt.mp g2
        rw [g1]; omega
      · exact absurd ((hr _ st).symm.trans (new h2)) (by decide)

/-! ## Each call -/

theorem has_blob (s : server_state) (d : Digest) : has s (blob_key d) = blob_map_has s.2.1 d := rfl

theorem has_result (s : server_state) (d : Digest) : has s (result_key d) = action_map_has s.2.2 d := rfl

/-- What is left after evictions is what the index has, whatever was there before. -/
theorem dropped_same (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) (key : index_key) :
    has (ix, (server_drop_evicted ix cas ac).2) key = index_has ix key := by
  obtain ⟨h1, h2⟩ := server_drop_evicted_eq ix hw cas ac
  obtain ⟨r, d⟩ := key
  cases r
  · simp only [has, blob_map_has, Bool.false_eq_true, ite_false, h1]
    show _ = index_has ix (blob_key d)
    cases index_has ix (blob_key d) <;> rfl
  · simp only [has, action_map_has, ite_true, h2]
    show _ = index_has ix (result_key d)
    cases index_has ix (result_key d) <;> rfl

/-- Something with its overhead fits, or is refused. -/
def fits (size limit : UInt64) : Prop := size.toNat + 256 ≤ limit.toNat

theorem server_put_spec {limit k ix} (h : Tidy limit k ix) (key : index_key) (size : UInt64) :
    (fits size limit ∧ 256 ≤ (size + 256).toNat ∧ ∃ g, Put ix key (size + 256) (server_put ix key size) g) ∨
      (¬ fits size limit ∧ server_put ix key size = (false, ix)) := by
  have hl := UInt64.toNat_lt limit
  have hz := UInt64.toNat_lt size
  have hm : (size + 256).toNat = (size.toNat + 256) % 2 ^ 64 := by
    rw [UInt64.toNat_add, show (256 : UInt64).toNat = 256 from rfl]
  by_cases hs : size + 256 < size
  · refine .inr ⟨?_, ?_⟩
    · have := UInt64.lt_iff_toNat_lt.mp hs
      unfold fits; omega
    · simp [server_put, ENTRY_OVERHEAD, hs]
  · have h1 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hs)
    have h2 : (size + 256).toNat = size.toNat + 256 := by omega
    have h3 : server_put ix key size = index_put ix key (size + 256) := by
      simp [server_put, ENTRY_OVERHEAD, hs]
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
      (FindMissingBlobs cas q, (server_use_blobs ix q.blob_digests q.n_blob_digests).2) := rfl

theorem server_Read_eq (ix : storage_index) (cas : blob_map) (q : ReadRequest) (x : ReadResponse) :
    server_Read ix cas q x = ((Read cas q x).1, (index_use ix (blob_key q.resource)).2, (Read cas q x).2) := rfl

theorem server_Write_eq {S : Type} [CArray S WriteRequest] (ix : storage_index) (cas : blob_map) (ac : action_map)
    (rs : S) (n : uint32_t) (x : WriteResponse) :
    server_Write ix cas ac rs n x =
      let d := (CArray.get rs 0).resource
      let w := Write cas rs n default
      if w.1 ≠ RPC_OK then (w.1, ix, cas, ac, x)
      else if cas_has cas d then (RPC_OK, (index_use ix (blob_key d)).2, cas, ac, w.2.2)
      else
        let p := server_put ix (blob_key d) d.size_bytes.toUInt64
        if p.1 then (RPC_OK, p.2, (server_drop_evicted p.2 w.2.1 ac).2.1, (server_drop_evicted p.2 w.2.1 ac).2.2, w.2.2)
        else (RPC_RESOURCE_EXHAUSTED, p.2, cas, ac, x) := by
  by_cases h : write_names_blob rs n = true
  · simp only [server_Write, h]
    generalize Write cas rs n default = w
    by_cases h1 : w.1 = RPC_OK
    · by_cases h2 : cas_has cas (CArray.get rs 0).resource = true
      · simp [h1, h2]
      · cases h3 : (server_put ix (blob_key (CArray.get rs 0).resource) (CArray.get rs 0).resource.size_bytes.toUInt64).1 <;>
          simp [h1, h2, h3, CStyle.CCast.cast]
    · simp [h1]
  · have h1 : (Write cas rs n default).1 = RPC_INVALID_ARGUMENT := by simp [Write_eq, h]
    have h2 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
    simp [server_Write, h, h1, h2]

/-- What `GetActionResult` uses, if it gives `r` for the action `d`. -/
def needs (cas : blob_map) (d : Digest) (r : ActionResult) (key : index_key) : Bool :=
  decide (key = result_key d) || (r.has_stdout_digest && decide (key = blob_key r.stdout_digest)) ||
    (r.has_stderr_digest && decide (key = blob_key r.stderr_digest)) ||
    blob_in r.output_files r.n_output_files.toNat key ||
    (blob_in r.output_directories r.n_output_directories.toNat key ||
      tree_file_in cas r.output_directories r.n_output_directories.toNat key)

theorem Touch.nodup {p ix ix'} (h : Touch p ix ix') (hd : (ix.ents.map (·.key)).Nodup) :
    (ix'.ents.map (·.key)).Nodup := h.keys ▸ hd

theorem server_GetActionResult_eq {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup)
    (cas : blob_map) (ac : action_map) (q : GetActionResultRequest) (x : ActionResult) :
    let g := GetActionResult ac cas q x
    ∃ ix', server_GetActionResult ix cas ac q x = (g.1, ix', g.2) ∧
      Touch (fun key => decide (g.1 = RPC_OK) && needs cas q.action_digest g.2 key) ix ix' := by
  have h2 : RPC_NOT_FOUND ≠ RPC_OK := by decide
  have refused : GetActionResult ac cas q x = (RPC_NOT_FOUND, x) → (GetActionResult ac cas q default).1 = RPC_NOT_FOUND →
      ∃ ix', server_GetActionResult ix cas ac q x = (RPC_NOT_FOUND, ix', x) ∧ Touch (fun _ => false) ix ix' := by
    intro _ h
    exact ⟨ix, by simp [server_GetActionResult, h, h2], Touch.none hw⟩
  have found : ∀ r, GetActionResult ac cas q default = (RPC_OK, r) →
      ∃ ix', server_GetActionResult ix cas ac q x = (RPC_OK, ix', r) ∧ Touch (needs cas q.action_digest r) ix ix' := by
    intro r h
    have t1 := index_use_touch hw hd (result_key q.action_digest)
    have t2 : ∃ i, i = (if r.has_stdout_digest then
        (index_use (index_use ix (result_key q.action_digest)).2 (blob_key r.stdout_digest)).2
        else (index_use ix (result_key q.action_digest)).2) ∧
        Touch (fun key => decide (key = result_key q.action_digest) ||
          (r.has_stdout_digest && decide (key = blob_key r.stdout_digest))) ix i := by
      refine ⟨_, rfl, ?_⟩
      cases r.has_stdout_digest
      · exact t1.of_eq (funext fun _ => by simp)
      · exact (t1.and (index_use_touch t1.wf (t1.nodup hd) _)).of_eq (funext fun _ => by simp)
    obtain ⟨i2, e2, t2⟩ := t2
    have t3 : ∃ i, i = (if r.has_stderr_digest then (index_use i2 (blob_key r.stderr_digest)).2 else i2) ∧
        Touch (fun key => decide (key = result_key q.action_digest) ||
          (r.has_stdout_digest && decide (key = blob_key r.stdout_digest)) ||
          (r.has_stderr_digest && decide (key = blob_key r.stderr_digest))) ix i := by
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
    cases hr : cas_has_result cas r
    · simpa [hf, hr, h2] using refused
    · simpa [hf, hr] using found

theorem server_UpdateActionResult_eq (ix : storage_index) (cas : blob_map) (ac : action_map)
    (q : UpdateActionResultRequest) (size : UInt64) (x : ActionResult) :
    server_UpdateActionResult ix cas ac q size x =
      let p := server_put ix (result_key q.action_digest) size
      let a := action_map_put ac q.action_digest q.action_result
      if p.1 then (RPC_OK, p.2, (server_drop_evicted p.2 cas a).2.1, (server_drop_evicted p.2 cas a).2.2, q.action_result)
      else (RPC_RESOURCE_EXHAUSTED, p.2, cas, ac, x) := by
  simp only [server_UpdateActionResult, UpdateActionResult_eq]
  cases (server_put ix (result_key q.action_digest) size).1 <;> simp

/-! ## Any call -/

/-- An upload of `d` may store it, with what it takes besides its data. -/
def stores (key : index_key) (size limit : UInt64) (key' : index_key) (size' : UInt64) : Prop :=
  key' = key ∧ size' = size + 256 ∧ fits size limit

/-- What an event may store. -/
def event_stores (limit : UInt64) (e : server_event) (key : index_key) (size : UInt64) : Prop :=
  (e.kind = SERVER_WRITE ∧
    let d := (CArray.get e.writes 0).resource
    stores (blob_key d) d.size_bytes.toUInt64 limit key size) ∨
  (e.kind = SERVER_UPDATE_RESULT ∧ stores (result_key e.update_result.action_digest) e.result_size limit key size)

theorem server_apply_eq (s : server_state) (e : server_event) : (server_apply s.1 s.2.1 s.2.2 e).2 =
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
  simp only [server_apply, beq_iff_eq]
  repeat' split
  all_goals rfl

/-- What `Write` does to the server. -/
theorem server_Write_effect {S : Type} [CArray S WriteRequest] {limit k s} (h : Good limit k s) (rs : S) (n : uint32_t)
    (x : WriteResponse) :
    let r := server_Write s.1 s.2.1 s.2.2 rs n x
    let d := (CArray.get rs 0).resource
    Effect (stores (blob_key d) d.size_bytes.toUInt64 limit) s (r.2.1, r.2.2.1, r.2.2.2.1) := by
  have nothing : ∀ {r}, Effect r s (s.1, s.2.1, s.2.2) := .use _ (Touch.none h.tidy.wf) rfl
  simp only [server_Write_eq]
  split
  · exact nothing
  · split
    · exact .use _ (index_use_touch h.tidy.wf h.tidy.keys _) rfl
    · rename_i h1 h2
      rcases server_put_spec h.tidy (blob_key (CArray.get rs 0).resource)
        (CArray.get rs 0).resource.size_bytes.toUInt64 with ⟨hf, hb, g, p⟩ | ⟨-, hp⟩
      · rw [ite_eq_left p.ok]
        refine .put _ _ g hb ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩ (dropped_same _ p.wf _ _)
          ⟨rfl, rfl, hf⟩ fun hh => ?_
        rw [← h.same, has_blob] at hh
        simp [cas_has, hh] at h2
      · rw [hp]; exact nothing

theorem server_UpdateActionResult_effect {limit k s} (h : Good limit k s) (q : UpdateActionResultRequest)
    (size : UInt64) (x : ActionResult) :
    let r := server_UpdateActionResult s.1 s.2.1 s.2.2 q size x
    Effect (stores (result_key q.action_digest) size limit) s (r.2.1, r.2.2.1, r.2.2.2.1) := by
  simp only [server_UpdateActionResult_eq]
  rcases server_put_spec h.tidy (result_key q.action_digest) size with ⟨hf, hb, g, p⟩ | ⟨-, hp⟩
  · rw [ite_eq_left p.ok]
    exact .put _ _ g hb ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩ (dropped_same _ p.wf _ _)
      ⟨rfl, rfl, hf⟩ fun _ => rfl
  · rw [hp]; exact .use _ (Touch.none h.tidy.wf) rfl

theorem Effect.weaken {r r' : index_key → UInt64 → Prop} {s s'} (h : Effect r s s') (hr : ∀ k n, r k n → r' k n) :
    Effect r' s s' := by
  cases h with
  | use p t same => exact .use p t same
  | put key size g big p same st new => exact .put key size g big p same (hr _ _ st) new
  | group eq => exact .group eq

theorem server_apply_effect {limit k s} (h : Good limit k s) (e : server_event) :
    Effect (event_stores limit e) s (server_apply s.1 s.2.1 s.2.2 e).2 := by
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

theorem Good.start (limit : UInt64) : Good limit 0 (index_new limit, cas_new, ac_new) := by
  have h : (index_new limit).ents = [] := rfl
  have hw : (index_new limit).Wf := Nat.zero_le _
  refine ⟨⟨hw, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_⟩, fun key => ?_⟩
  all_goals simp [h]
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw, h]
  cases hr : key.is_result <;>
    simp [has, hr, action_map_has, blob_map_has, cas_new, ac_new, blob_map_empty, action_map_empty, default]

theorem good_after {S : Type} [CArray S server_event] (limit : UInt64) (events : S) (k : Nat) (hk : k < 2 ^ 64) :
    Good limit k (server_after events (index_new limit, cas_new, ac_new) k) := by
  induction k with
  | zero => exact Good.start limit
  | succ k ih => exact (ih (by omega)).next hk (server_apply_effect (ih (by omega)) _)

theorem good_run {S : Type} [CArray S server_event] (limit : UInt64) (events : S) (n : uint64_t) :
    Good limit n.toNat (server_run (index_new limit) cas_new ac_new events n).2 := by
  rw [server_run_eq]
  exact good_after limit events _ (UInt64.toNat_lt n)
