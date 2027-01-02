module

public import spec.claims.ActionCache.Model
public import impl.Shards
public import impl.proofs.Store
public import impl.proofs.spec.model.service.ActionCache
public import impl.proofs.spec.requirements.Uses

/-! Proof that the action cache answers as the model's, given what the storage has, and that it looks up all blobs of a result that it
gives. -/

@[expose] public section

namespace ActionCache

/-- What ties the blobs that the server finds, by `blob?`, to a store of the model's. -/
structure Ties (cas : blob_map) (blob? : Digest → Option ByteArray) : Prop where
  /-- It finds what `cas` has, and the empty blob. -/
  same : ∀ d, (if d = Digest.of Blob.empty then some Blob.empty else cas.find d) =
    (blob? d).map toBlob
  /-- `tree_of`, of which the model says nothing, is what the server decodes. -/
  tree : ∀ d data, blob? d = some data → tree_of (toBlob data) = toTree data
  /-- No blob is too large to count its bytes, and no tree its files. -/
  size : ∀ d data, blob? d = some data → data.size < 2 ^ 63
  files : ∀ d data files, blob? d = some data → Messages.treeFiles data = some files →
    files.size < 2 ^ 32

/-- `x` gives `b`, and looks up at least `all` if that is true. -/
def Looks (x : StateM (List Digest) Bool) (b : Bool) (all : Digest → Prop) : Prop :=
  ∀ log, ∃ log', x.run log = (b, log') ∧ (∀ d ∈ log, d ∈ log') ∧ (b = true → ∀ d, all d → d ∈ log')

/-- `hasAll` says whether all of some blobs are there, and has looked all of them up if so, but for the empty one: that is always there, and
need not be stored. -/
def AsksAll (blob? : Digest → Option ByteArray)
    (hasAll : Array Digest → StateM (List Digest) Bool) : Prop :=
  ∀ digests, Looks (hasAll digests) (digests.all fun d => (blob? d).isSome) fun d =>
    d ∈ digests ∧ d ≠ Store.emptyDigest

theorem Looks.weaken {x b p q} (h : Looks x b p) (hq : ∀ d, q d → p d) : Looks x b q := fun log => by
  obtain ⟨l, h1, h2, h3⟩ := h log
  exact ⟨l, h1, h2, fun hb d hd => h3 hb d (hq d hd)⟩

theorem Looks.pure {p : Digest → Prop} (b : Bool) (h : b = true → ∀ d, ¬ p d) : Looks (pure b) b p :=
  fun log => ⟨log, rfl, fun _ h => h, fun hb d hd => absurd hd (h hb d)⟩

theorem Looks.and {x y b c p q} (h : Looks x b p) (h' : Looks y c q) :
    Looks (do if !(← x) then return false else y) (b && c) fun d => p d ∨ q d := fun log => by
  obtain ⟨l, h1, h2, h3⟩ := h log
  obtain ⟨l', h1', h2', h3'⟩ := h' l
  cases b
  · refine ⟨l, ?_, h2, by simp⟩
    simp only [StateT.run_bind, h1]
    rfl
  · refine ⟨l', ?_, fun d hd => h2' d (h2 d hd), fun hc d hd => ?_⟩
    · simp only [StateT.run_bind, h1]
      exact h1'
    · exact hd.elim (fun hd => h2' d (h3 rfl d hd)) (h3' (by simpa using hc) d)

theorem Looks.all {f : Digest → StateM (List Digest) Bool} {p : Digest → Bool} {need : Digest → Digest → Prop}
    (h : ∀ d, Looks (f d) (p d) (need d)) (ds : Array Digest) :
    Looks (ds.allM f) (ds.all p) fun x => ∃ d ∈ ds, need d x := by
  rw [← Array.allM_toList, ← Array.all_toList]
  suffices hs : Looks (ds.toList.allM f) (ds.toList.all p) fun x => ∃ d ∈ ds.toList, need d x from
    hs.weaken fun x ⟨d, hd, hx⟩ => ⟨d, Array.mem_toList_iff.mpr hd, hx⟩
  induction ds.toList with
  | nil =>
    rw [List.allM_nil]
    exact Looks.pure true (by simp)
  | cons d ds ih =>
    have he : List.allM f (d :: ds) = (do if !(← f d) then return false else ds.allM f) := by
      rw [List.allM_cons]
      exact bind_congr fun b => by cases b <;> rfl
    rw [he, List.all_cons]
    exact ((h d).and ih).weaken (by simp)

section
variable {cas : blob_map} {blob? : Digest → Option ByteArray}

theorem oneByOne_asks : AsksAll blob? (oneByOne blob?) := fun ds =>
  (Looks.all (f := fun d => do return (← recorded blob? d).isSome) (p := fun d => (blob? d).isSome) (need := fun d x => x = d)
    (fun d log => ⟨d :: log, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ _ hx => hx ▸ List.mem_cons_self⟩) ds).weaken
    fun x hx => ⟨x, hx.1, rfl⟩

/-! ### Asking shards -/

theorem withEmpty_filter (p : Digest → Bool) (hp : p Store.emptyDigest = true) (ds : List Digest) :
    Shards.withEmpty ds ((ds.filter (· != Store.emptyDigest)).map p) = ds.map p := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d = Store.emptyDigest
    · subst h; simp [Shards.withEmpty, hp, ih]
    · simp [Shards.withEmpty, h, ih]

theorem run_present (he : (blob? Store.emptyDigest).isSome) (ds log : List Digest) :
    (Shards.present (found blob?) ds).run log =
      (ds.map fun d => (blob? d).isSome, ds.filter (· != Store.emptyDigest) ++ log) := by
  show (Shards.withEmpty ds ((ds.filter (· != Store.emptyDigest)).map fun d => (blob? d).isSome), _) = _
  rw [withEmpty_filter (fun d => (blob? d).isSome) he]

theorem shards_look (he : (blob? Store.emptyDigest).isSome) (ds : List Digest) :
    Looks (Shards.hasAll (found blob?) ds) (ds.all fun d => (blob? d).isSome) fun d => d ∈ ds ∧ d ≠ Store.emptyDigest := by
  fun_induction Shards.hasAll (found blob?) ds with
  | case1 => exact Looks.pure true (by simp)
  | case2 ds h ih =>
    have hsplit := List.take_append_drop Shards.maxAtOnce ds
    intro log
    obtain ⟨l, h1, h2, h3⟩ := ih (((ds.take Shards.maxAtOnce).filter (· != Store.emptyDigest)) ++ log)
    have hall : (ds.all fun d => (blob? d).isSome) = (((ds.take Shards.maxAtOnce).all fun d => (blob? d).isSome) &&
        (ds.drop Shards.maxAtOnce).all fun d => (blob? d).isSome) := by rw [← List.all_append, hsplit]
    have hid : ((ds.take Shards.maxAtOnce).map fun d => (blob? d).isSome).all id =
        (ds.take Shards.maxAtOnce).all fun d => (blob? d).isSome := by rw [List.all_map]; rfl
    simp only [StateT.run_bind, run_present he, hall]
    show ∃ log', StateT.run (if ((ds.take Shards.maxAtOnce).map fun d => (blob? d).isSome).all id = true then
      Shards.hasAll (found blob?) (ds.drop Shards.maxAtOnce) else pure false) _ = _ ∧ _
    rw [hid]
    cases ht : (ds.take Shards.maxAtOnce).all fun d => (blob? d).isSome with
    | false => exact ⟨_, rfl, fun d hd => List.mem_append_right _ hd, by simp⟩
    | true =>
      refine ⟨l, h1, fun d hd => h2 d (List.mem_append_right _ hd), fun hb d hd => ?_⟩
      rw [← hsplit, List.mem_append] at hd
      rcases hd with ⟨hd | hd, hn⟩
      · exact h2 d (List.mem_append_left _ (List.mem_filter.mpr ⟨hd, by simpa using hn⟩))
      · exact h3 (by simpa using hb) d ⟨hd, hn⟩

theorem shards_ask (he : (blob? Store.emptyDigest).isSome) :
    AsksAll blob? fun ds => Shards.hasAll (found blob?) ds.toList := fun ds => by
  have := shards_look he ds.toList
  simpa using this

variable {hasAll : Array Digest → StateM (List Digest) Bool} (hall : AsksAll blob? hasAll)

/-- Whether the tree is there with all its files. -/
def treeThere (blob? : Digest → Option ByteArray) (d : Digest) : Bool :=
  match (blob? d).bind Messages.treeFiles with
  | none => false
  | some files => files.all fun d => (blob? d).isSome

include hall in
theorem looks_hasTree (d : Digest) : Looks (hasTree (recorded blob?) hasAll d) (treeThere blob? d) fun x =>
    x ≠ Store.emptyDigest ∧ (x = d ∨ ∃ files, (blob? d).bind Messages.treeFiles = some files ∧ x ∈ files) := by
  have h : ∀ log, (hasTree (recorded blob?) hasAll d).run log = (match (blob? d).bind Messages.treeFiles with
      | none => (false, d :: log)
      | some files => (hasAll files).run (d :: log)) := by
    intro log
    have hr : (recorded blob? d).run log = (blob? d, d :: log) := rfl
    simp only [hasTree, StateT.run_bind, hr]
    cases blob? d with
    | none => rfl
    | some tree =>
      show (match Messages.treeFiles tree with
        | some files => _ | _ => _ : StateM (List Digest) Bool).run (d :: log) = match Messages.treeFiles tree with
          | none => _ | some files => _
      cases Messages.treeFiles tree <;> rfl
  intro log
  rw [h log, treeThere]
  cases (blob? d).bind Messages.treeFiles with
  | none => exact ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, by simp⟩
  | some files =>
    obtain ⟨l, h1, h2, h3⟩ := hall files (d :: log)
    refine ⟨l, h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun hb x hx => ?_⟩
    rcases hx with ⟨hn, rfl | ⟨fs, hf, hx⟩⟩
    · exact h2 _ List.mem_cons_self
    · exact h3 hb x ⟨Option.some.inj hf ▸ hx, hn⟩

/-- Whether all that a result refers to is there. -/
def allThere (blob? : Digest → Option ByteArray) (r : Messages.ResultBlobs) : Bool :=
  r.files.all (fun d => (blob? d).isSome) && (r.stdout.all (fun d => (blob? d).isSome) &&
    (r.stderr.all (fun d => (blob? d).isSome) && r.trees.all (treeThere blob?)))

include hall in
theorem looks_complete (r : Messages.ResultBlobs) :
    Looks (complete (recorded blob?) hasAll r) (allThere blob? r) fun x =>
      x ≠ Store.emptyDigest ∧ (x ∈ r.files ∨ r.stdout = some x ∨ r.stderr = some x ∨ ∃ d ∈ r.trees, x = d ∨
        ∃ files, (blob? d).bind Messages.treeFiles = some files ∧ x ∈ files) := by
  have h := ((hall (r.files ++ r.stdout.toArray ++ r.stderr.toArray)).and
    (Looks.all (looks_hasTree hall) r.trees)).weaken (q := fun x =>
      x ≠ Store.emptyDigest ∧ (x ∈ r.files ∨ r.stdout = some x ∨ r.stderr = some x ∨ ∃ d ∈ r.trees, x = d ∨
        ∃ files, (blob? d).bind Messages.treeFiles = some files ∧ x ∈ files)) fun x hx => by
    obtain ⟨hn, hx⟩ := hx
    have hx : (x ∈ r.files ∨ r.stdout = some x ∨ r.stderr = some x) ∨ ∃ d ∈ r.trees, x = d ∨
        ∃ files, (blob? d).bind Messages.treeFiles = some files ∧ x ∈ files := by simpa [or_assoc] using hx
    refine hx.imp (fun hx => ⟨by simpa [or_assoc] using hx, hn⟩) fun ⟨d, hd, hx⟩ => ⟨d, hd, hn, hx⟩
  have he : allThere blob? r = ((r.files ++ r.stdout.toArray ++ r.stderr.toArray).all (fun d => (blob? d).isSome) &&
      r.trees.all (treeThere blob?)) := by
    obtain ⟨files, stdout, stderr, trees⟩ := r
    cases stdout <;> cases stderr <;> simp [allThere, Bool.and_assoc]
  rw [he]; exact h

end

/-- An array of digests, as a C function searches it. -/
theorem contain_mem (ds : Array Digest) (hn : ds.size < 2 ^ 32) (d : Digest) :
    Digest.is_among ds ds.size.toUInt32 d = true ↔ d ∈ ds := by
  have hs : ds.size.toUInt32.toNat = ds.size := by simp; omega
  rw [has_digest_array, hs, Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [getElem!_pos _ i hi] at h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [getElem!_pos _ i hi]⟩

/-- What a C function finds for all of them. -/
theorem all_index {p : Digest → Bool} (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    (∀ i : uint32_t, i < ds.size.toUInt32 → p (CArray.getU ds (UInt32.toUSize i)) = true) ↔ ds.all p = true := by
  have hs : ds.size.toUInt32.toNat = ds.size := by simp; omega
  have hg (i : uint32_t) : CArray.getU ds (UInt32.toUSize i) = ds[i.toNat]! := by simp [CArray.getU]
  simp only [hg, UInt32.lt_iff_toNat_lt, hs]
  rw [Array.all_eq_true]
  constructor
  · intro h i hi
    have hi' : i.toUInt32.toNat = i := by simp; omega
    have := h i.toUInt32 (by rw [hi']; exact hi)
    rwa [hi', getElem!_pos _ i hi] at this
  · intro h i hi
    rw [getElem!_pos ds _ hi]; exact h _ hi

section
variable {cas : blob_map} {blob? : Digest → Option ByteArray} (h : Ties cas blob?)
include h

theorem Ties.empty : (blob? Store.emptyDigest).isSome := by
  have := h.same Store.emptyDigest
  rw [Store.emptyDigest_eq, if_pos rfl] at this
  rw [Store.emptyDigest_eq]
  cases hb : blob? (Digest.of Blob.empty) <;> simp [hb] at this ⊢

theorem Ties.has (d : Digest) : Cas.has cas d = (blob? d).isSome := by
  rw [cas_has_eq, stored, h.same, Option.isSome_map]

theorem Ties.tree_at {d : Digest} {data : ByteArray} (hd : blob? d = some data) (x : Blob) :
    tree_of (Cas.read_whole cas d x).2 = toTree data := by
  have hs := h.size d data hd
  rw [read_whole_eq, stored, h.same, hd, ← h.tree d data hd]
  show tree_of (Blob.rest (toBlob data) 0) = _
  rw [rest_of_blob_toBlob data 0 (by omega) (by simp)]
  simp

theorem Ties.has_all (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    Cas.can_all_be_read cas ds ds.size.toUInt32 = ds.all fun d => (blob? d).isSome := by
  rw [Bool.eq_iff_iff, cas_has_all_iff]
  simp only [h.has]
  exact all_index (p := fun d => (blob? d).isSome) ds hn

theorem Ties.has_tree (d : Digest) : Tree.is_complete cas d = treeThere blob? d := by
  rw [cas_has_tree_eq cas d default, h.has, treeThere]
  cases hd : blob? d with
  | none => rfl
  | some data =>
    rw [h.tree_at hd, toTree]
    show _ = match Messages.treeFiles data with | none => false | some files => files.all fun d => (blob? d).isSome
    cases hf : Messages.treeFiles data with
    | none => rfl
    | some files => simp [h.has_all files (h.files d data files hd hf)]

theorem Ties.has_result {data : ByteArray} {r : Messages.ResultBlobs} {result : ActionResult}
    (hr : Messages.actionResultBlobs data = some r) (hm : toModel data = some result)
    (hf : r.files.size < 2 ^ 32) (ht : r.trees.size < 2 ^ 32) :
    ActionResult.is_complete cas result = allThere blob? r := by
  rw [toModel, hr] at hm
  cases hm
  have h1 : Tree.are_complete cas r.trees r.trees.size.toUInt32 = r.trees.all (treeThere blob?) := by
    rw [Bool.eq_iff_iff, are_complete_iff]
    simp only [h.has_tree]
    exact all_index r.trees ht
  rw [cas_has_result_eq, allThere, h1, h.has_all r.files hf]
  obtain ⟨files, stdout, stderr, trees⟩ := r
  cases stdout <;> cases stderr <;> simp [h.has, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

/-- If all is there, what the result refers to is among what `looks_complete` says. -/
theorem Ties.refers {data : ByteArray} {r : Messages.ResultBlobs} {result : ActionResult}
    (hr : Messages.actionResultBlobs data = some r) (hm : toModel data = some result)
    (hf : r.files.size < 2 ^ 32) (ht : r.trees.size < 2 ^ 32) (ha : allThere blob? r = true)
    (d : Digest) (hd : ActionResult.refers_to cas result d = true) :
    d ∈ r.files ∨ r.stdout = some d ∨ r.stderr = some d ∨ ∃ t ∈ r.trees, d = t ∨
      ∃ files, (blob? t).bind Messages.treeFiles = some files ∧ d ∈ files := by
  rw [toModel, hr] at hm
  cases hm
  rw [result_refers_to_eq] at hd
  simp only [Bool.or_eq_true, contain_mem _ hf, contain_mem _ ht, trees_contain_iff] at hd
  rcases hd with ((hd | hd) | hd) | hd | ⟨i, hi, hd⟩
  · cases ho : r.stdout <;> simp [ho] at hd ⊢
    exact .inr (.inl hd)
  · cases ho : r.stderr <;> simp [ho] at hd ⊢
    exact .inr (.inr (.inl hd))
  · exact .inl hd
  · exact .inr (.inr (.inr ⟨d, hd, .inl rfl⟩))
  · have hs : r.trees.size.toUInt32.toNat = r.trees.size := by simp; omega
    have hi' : i.toNat < r.trees.size := by have := UInt32.lt_iff_toNat_lt.mp hi; omega
    have hg : CArray.getU r.trees (UInt32.toUSize i) = r.trees[i.toNat] := by
      rw [← getElem!_pos r.trees i.toNat hi']; simp [CArray.getU]
    rw [hg] at hd
    refine .inr (.inr (.inr ⟨_, Array.getElem_mem hi', .inr ?_⟩))
    have ha' : treeThere blob? r.trees[i.toNat] = true := by
      simp only [allThere, Bool.and_eq_true] at ha
      exact Array.all_eq_true.mp ha.2.2.2 _ hi'
    generalize r.trees[i.toNat] = t at hd ha'
    simp only [_root_.tree_at] at hd
    cases hb : blob? t with
    | none => simp [treeThere, hb] at ha'
    | some data =>
      rw [h.tree_at hb, toTree] at hd
      show ∃ files, Messages.treeFiles data = some files ∧ _
      cases hx : Messages.treeFiles data with
      | none => rw [hx] at hd; simp [has_digest_zero] at hd
      | some files =>
        rw [hx] at hd
        exact ⟨files, rfl, (contain_mem files (h.files t data files hb hx) d).mp hd⟩

/-- `GetActionResult` answers as the model, and if it gives a result, it has looked up all that this refers to. -/
theorem get_is_the_models {hasAll : Array Digest → StateM (List Digest) Bool} (hall : AsksAll blob? hasAll)
    (ac : action_map) (q : GetActionResultRequest) (out : ActionResult)
    (found : Option ByteArray) (hac : ac.find q.action_digest = found.bind toModel)
    (hn : ∀ data r, found = some data → Messages.actionResultBlobs data = some r →
      r.files.size < 2 ^ 32 ∧ r.trees.size < 2 ^ 32) :
    let r := (get (recorded blob?) hasAll (find found)).run []
    ∃ result, ActionCache.GetActionResult ac cas q out = (r.1.1, result) ∧
      if r.1.1 = RPC_OK then toModel r.1.2 = some result ∧
          ∀ d, ActionResult.refers_to cas result d = true → d = Store.emptyDigest ∨ d ∈ r.2
      else result = out := by
  have h0 : RPC_NOT_FOUND ≠ RPC_OK := by decide
  rw [GetActionResult_eq, hac]
  cases found with
  | none => exact ⟨out, rfl, rfl⟩
  | some data =>
    cases hr : Messages.actionResultBlobs data with
    | none =>
      have h1 : find (some data) = none := by simp [find, hr]
      have h2 : toModel data = none := by simp [toModel, hr]
      simp only [Option.bind_some, h1, h2]
      exact ⟨out, rfl, rfl⟩
    | some r =>
      obtain ⟨n1, n2⟩ := hn data r rfl hr
      have h1 : find (some data) = some (data, r) := by simp [find, hr]
      obtain ⟨result, h2⟩ : ∃ result, toModel data = some result := by simp [toModel, hr]
      obtain ⟨log, l1, -, l3⟩ := looks_complete hall r []
      have h3 : (get (recorded blob?) hasAll (some (data, r))).run [] =
          (if allThere blob? r then (RPC_OK, data) else (RPC_NOT_FOUND, .empty), log) := by
        simp only [get, StateT.run_bind, l1]
        cases allThere blob? r <;> rfl
      simp only [Option.bind_some, h1, h2, h3, h.has_result hr h2 n1 n2]
      cases ha : allThere blob? r
      · exact ⟨out, rfl, by simp [h0]⟩
      · exact ⟨result, rfl, by
          simpa [h2] using fun d hd => Classical.or_iff_not_imp_left.mpr fun hn => l3 ha d ⟨hn, h.refers hr h2 n1 n2 ha d hd⟩⟩

end

/-- `UpdateActionResult` stores what decodes, once and as it is, and nothing else. -/
theorem update_eq (put : ByteArray → Bool) (result : ByteArray) :
    (update (recordedPut put) result).run [] = if (toModel result).isNone then (RPC_INVALID_ARGUMENT, [])
      else (if put result then RPC_OK else RPC_RESOURCE_EXHAUSTED, [result]) := by
  cases hr : Messages.actionResultBlobs result <;> cases hp : put result <;>
    simp [update, toModel, recordedPut, hr, hp] <;> rfl

end ActionCache
