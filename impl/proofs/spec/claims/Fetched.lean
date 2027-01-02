module

public import spec.claims.Fetched
import all spec.claims.Fetched

/-! Proves the properties of `spec.claims.Fetched`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Fetched

public section

namespace Fetched

/-- Whatever `x` does, the call keeps its result, and has at most `more` bytes besides at once. -/
def Keeps {α : Type} (more : Nat) (x : StateM Held α) : Prop :=
  ∀ held, (x.run held).2.result = held.result ∧ (x.run held).2.most ≤ max held.most (held.result + more)

theorem Keeps.pure {α : Type} {more : Nat} (a : α) : Keeps more (pure a) := fun held => ⟨rfl, Nat.le_max_left ..⟩

theorem Keeps.bind {α β : Type} {more : Nat} {x : StateM Held α} {f : α → StateM Held β} (hx : Keeps more x)
    (hf : ∀ a, Keeps more (f a)) : Keeps more (x >>= f) := fun held => by
  have h1 := hx held
  have h2 := hf (x.run held).1 (x.run held).2
  rw [StateT.run_bind]
  show (((f (x.run held).1).run (x.run held).2)).2.result = _ ∧ (((f (x.run held).1).run (x.run held).2)).2.most ≤ _
  rw [h1.1] at h2
  exact ⟨h2.1, by omega⟩

theorem Keeps.allM {more : Nat} {f : Digest → StateM Held Bool} : ∀ ds : List Digest, (∀ d ∈ ds, Keeps more (f d)) → Keeps more (ds.allM f)
  | [], _ => by rw [List.allM_nil]; exact .pure _
  | d :: ds, h => by
    rw [List.allM_cons]
    refine .bind (h d List.mem_cons_self) fun b => ?_
    cases b
    · exact .pure _
    · exact Keeps.allM ds fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem hasAll_keeps (s : OnShards) (more : Nat) (ds : Array Digest) : Keeps more (hasAll s ds) := .pure _

theorem blob_keeps (s : OnShards) (d : Digest) : Keeps (Shards.most (blobKey d)) (blob? s d) := fun held => by
  simp only [blob?, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, answer, Shards.fits]
  split
  · exact ⟨rfl, Nat.le_max_left ..⟩
  · cases hd : s.blob d with
    | none => exact ⟨rfl, Nat.le_max_left ..⟩
    | some data =>
      by_cases h : data.size ≤ Shards.most (blobKey d)
      · simp only [h, decide_true, if_true]
        exact ⟨rfl, by show max _ _ ≤ _; omega⟩
      · simp only [h, decide_false]
        exact ⟨rfl, Nat.le_max_left ..⟩

theorem le_foldl_max (l : List Nat) : ∀ first, first ≤ l.foldl max first ∧ ∀ n ∈ l, n ≤ l.foldl max first := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro first
    have h := ih (max first a)
    refine ⟨by simp only [List.foldl_cons]; omega, fun n hn => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · omega
    · exact h.2 n hn

/-- The size of the largest tree that `Room.forResult` counts. -/
def largest (blobs : Messages.ResultBlobs) : Nat :=
  ((blobs.trees.toList.map (·.size_bytes.toNatClampNeg)).filter (· ≤ MAX_CAS_BLOB_SIZE_BYTES.toNatClampNeg)).foldl max 0

theorem most_blob (d : Digest) :
    Shards.most (blobKey d) = if d.size_bytes > MAX_CAS_BLOB_SIZE_BYTES then 0 else d.size_bytes.toNatClampNeg := rfl

theorem most_le_largest (blobs : Messages.ResultBlobs) (d : Digest) (hd : d ∈ blobs.trees.toList) :
    Shards.most (blobKey d) ≤ largest blobs := by
  rw [most_blob]
  by_cases h : d.size_bytes > MAX_CAS_BLOB_SIZE_BYTES
  · rw [if_pos h]; exact Nat.zero_le _
  · rw [if_neg h]
    refine (le_foldl_max _ 0).2 _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hd, ?_⟩)
    have h : d.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES := Int64.not_lt.mp h
    have := Int64.le_iff_toInt_le.mp h
    simp only [decide_eq_true_eq, Int64.toNatClampNeg]
    omega

theorem Keeps.mono {α : Type} {a b : Nat} {x : StateM Held α} (h : Keeps a x) (hab : a ≤ b) : Keeps b x := fun held =>
  ⟨(h held).1, by have := (h held).2; omega⟩

theorem get_keeps (s : OnShards) (result : ByteArray) (blobs : Messages.ResultBlobs) :
    Keeps (largest blobs) (ActionCache.get (blob? s) (hasAll s) (some (result, blobs))) := by
  have htree : ∀ d ∈ blobs.trees.toList, Keeps (largest blobs) (ActionCache.hasTree (blob? s) (hasAll s) d) := fun d hd => by
    refine .bind ((blob_keeps s d).mono (most_le_largest blobs d hd)) fun tree => ?_
    cases tree with
    | none => exact .pure _
    | some tree =>
      show Keeps _ (match Messages.treeFiles tree with | some files => _ | _ => _)
      cases Messages.treeFiles tree with
      | none => exact .pure _
      | some files => exact hasAll_keeps s _ _
  have hc : Keeps (largest blobs) (ActionCache.complete (blob? s) (hasAll s) blobs) := by
    refine .bind (hasAll_keeps s _ _) fun b => ?_
    cases b
    · exact .pure _
    · show Keeps _ (blobs.trees.allM _)
      rw [← Array.allM_toList]
      exact Keeps.allM _ htree
  refine .bind hc fun b => ?_
  cases b <;> exact .pure _

/-- What a call does, in its four cases: nothing is there, the result does not fit, it fits without its trees, or with them. -/
theorem call_none (s : OnShards) (room : Nat) (h : s.result = none) : call s room = (.ok (RPC_NOT_FOUND, .empty), {}) := by
  simp only [call, ActionCache.getWithin, StateT.run_bind, result?, h, answer]
  rfl

theorem call_long (s : OnShards) (room : Nat) (data : ByteArray) (h : s.result = some data) (hl : room < data.size) :
    call s room = (.error data.size, {}) := by
  have hl : ¬ data.size ≤ room := by omega
  simp only [call, ActionCache.getWithin, result?, h, answer, Shards.fits, hl, decide_false]
  rfl

theorem call_fits (s : OnShards) (room : Nat) (data : ByteArray) (h : s.result = some data) (hl : data.size ≤ room) :
    call s room = if ActionCache.roomFor (ActionCache.find (some data)) > room
      then (.error (ActionCache.roomFor (ActionCache.find (some data))), { result := data.size, most := data.size })
      else let r := (ActionCache.get (blob? s) (hasAll s) (ActionCache.find (some data))).run { result := data.size, most := data.size }
        (.ok r.1, r.2) := by
  simp only [call, ActionCache.getWithin, result?, h, answer, Shards.fits, hl, decide_true, if_true]
  have : max ({} : Held).most data.size = data.size := by simp
  split
  · rename_i hn
    show StateT.run (if _ then _ else _ : StateM Held _) { result := data.size, most := max 0 data.size } = _
    rw [if_pos hn, Nat.zero_max]; rfl
  · rename_i hn
    show StateT.run (if _ then _ else _ : StateM Held _) { result := data.size, most := max 0 data.size } = _
    rw [if_neg hn, Nat.zero_max]; rfl

theorem roomFor_some (data : ByteArray) (blobs : Messages.ResultBlobs) :
    ActionCache.roomFor (some (data, blobs)) = Room.needs (data.size + largest blobs) := by
  simp only [ActionCache.roomFor, Room.forResult, largest]

theorem find_some (data : ByteArray) :
    ActionCache.find (some data) = none ∨ ∃ blobs, ActionCache.find (some data) = some (data, blobs) := by
  cases h : Messages.actionResultBlobs data with
  | none => left; simp [ActionCache.find, h]
  | some blobs => exact .inr ⟨blobs, by simp [ActionCache.find, h]⟩

theorem most_held (s : OnShards) (room : Nat) : (call s room).2.most ≤ max room 65535 := by
  cases h : s.result with
  | none => rw [call_none s room h]; exact Nat.zero_le _
  | some data =>
    by_cases hl : data.size ≤ room
    · rw [call_fits s room data h hl]
      split
      · show data.size ≤ _; omega
      · rename_i hn
        rcases find_some data with hf | ⟨blobs, hf⟩
        · rw [hf]; show data.size ≤ _; omega
        · rw [hf] at hn ⊢
          have hk := (get_keeps s data blobs { result := data.size, most := data.size }).2
          rw [roomFor_some] at hn
          have hw : Room.firstWindow = 65535 := rfl
          rw [Room.needs] at hn
          refine Nat.le_trans hk ?_
          show max data.size (data.size + largest blobs) ≤ _
          by_cases hs : data.size + largest blobs ≤ Room.firstWindow
          · omega
          · rw [if_neg hs] at hn; omega
    · rw [call_long s room data h (by omega)]; exact Nat.zero_le _

/-- A call that has room for the result and what it refers to is answered. -/
theorem answered (s : OnShards) (room : Nat) (data : ByteArray) (h : s.result = some data) (hl : data.size ≤ room)
    (hr : ActionCache.roomFor (ActionCache.find (some data)) ≤ room) : (call s room).1.toBool = true := by
  rw [call_fits s room data h hl, if_neg (by omega)]; rfl

/-- Whether the call is answered after it has asked for room so many times, each time getting what it asked for. -/
def answeredAfter (s : OnShards) (room : Nat) : Nat → Bool
  | 0 => (call s room).1.toBool
  | times + 1 => match (call s room).1 with
    | .ok _ => true
    | .error need => answeredAfter s need times

theorem answeredAfter_of_answered (s : OnShards) (room times : Nat) (h : (call s room).1.toBool = true) :
    answeredAfter s room times = true := by
  cases times with
  | zero => exact h
  | succ times =>
    simp only [answeredAfter]
    cases hc : (call s room).1 with
    | ok _ => rfl
    | error e => rw [hc] at h; cases h

theorem size_le_roomFor (data : ByteArray) (room : Nat) (h : room < ActionCache.roomFor (ActionCache.find (some data))) :
    data.size ≤ ActionCache.roomFor (ActionCache.find (some data)) := by
  rcases find_some data with hf | ⟨blobs, hf⟩
  · rw [hf] at h; exact absurd h (Nat.not_lt_zero _)
  · rw [hf, roomFor_some, Room.needs] at h ⊢
    split at h
    · omega
    · rename_i hn; rw [if_neg hn]; omega

/-- With room for the result, once more is enough. -/
theorem answered_once_more (s : OnShards) (room : Nat) (data : ByteArray) (h : s.result = some data) (hl : data.size ≤ room) :
    answeredAfter s room 1 = true := by
  by_cases hr : ActionCache.roomFor (ActionCache.find (some data)) ≤ room
  · exact answeredAfter_of_answered _ _ _ (answered s room data h hl hr)
  · simp only [answeredAfter, call_fits s room data h hl, if_pos (Nat.lt_of_not_le hr)]
    exact answered s _ data h (size_le_roomFor data room (by omega)) (Nat.le_refl _)

theorem gives_up_for_more (s : OnShards) (room need : Nat) (h : (call s room).1 = .error need) : room < need := by
  cases hs : s.result with
  | none => rw [call_none s room hs] at h; cases h
  | some data =>
    by_cases hl : data.size ≤ room
    · rw [call_fits s room data hs hl] at h
      split at h
      · rename_i hr; cases h; exact hr
      · cases h
    · rw [call_long s room data hs (by omega)] at h; cases h; omega

/-- `x` gives the same whatever the call held before. -/
def Same {α : Type} (x : StateM Held α) : Prop := ∀ a b, (x.run a).1 = (x.run b).1

theorem Same.bind {α β : Type} {x : StateM Held α} {f : α → StateM Held β} (hx : Same x) (hf : ∀ a, Same (f a)) : Same (x >>= f) :=
  fun a b => by
    rw [StateT.run_bind, StateT.run_bind]
    show ((f (x.run a).1).run (x.run a).2).1 = ((f (x.run b).1).run (x.run b).2).1
    rw [hx a b]; exact hf _ _ _

theorem Same.pure {α : Type} (a : α) : Same (pure a) := fun _ _ => rfl

theorem Same.allM {f : Digest → StateM Held Bool} (h : ∀ d, Same (f d)) : ∀ ds : List Digest, Same (ds.allM f)
  | [] => by rw [List.allM_nil]; exact .pure _
  | d :: ds => by
    rw [List.allM_cons]
    refine .bind (h d) fun b => ?_
    cases b
    · exact .pure _
    · exact Same.allM h ds

theorem blob_same (s : OnShards) (d : Digest) : Same (blob? s d) := fun a b => by
  simp only [blob?, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rfl
  · split <;> rfl

theorem get_same (s : OnShards) (found : Option (ByteArray × Messages.ResultBlobs)) :
    Same (ActionCache.get (blob? s) (hasAll s) found) := by
  cases found with
  | none => exact .pure _
  | some found =>
    obtain ⟨result, blobs⟩ := found
    have htree (d : Digest) : Same (ActionCache.hasTree (blob? s) (hasAll s) d) := by
      refine .bind (blob_same s d) fun tree => ?_
      cases tree with
      | none => exact .pure _
      | some tree =>
        show Same (match Messages.treeFiles tree with | some files => _ | _ => _)
        cases Messages.treeFiles tree with
        | none => exact .pure _
        | some files => exact .pure _
    have hc : Same (ActionCache.complete (blob? s) (hasAll s) blobs) := by
      refine .bind (.pure _) fun b => ?_
      cases b
      · exact .pure _
      · show Same (blobs.trees.allM _)
        rw [← Array.allM_toList]
        exact Same.allM htree _
    refine .bind hc fun b => ?_
    cases b <;> exact .pure _

theorem usual_answer (s : OnShards) (room : Nat) (said : rpc_code × ByteArray) (h : (call s room).1 = .ok said) :
    said = ((ActionCache.get (blob? s) (hasAll s) (ActionCache.find s.result)).run {}).1 := by
  cases hs : s.result with
  | none => rw [call_none s room hs] at h; cases h; rfl
  | some data =>
    by_cases hl : data.size ≤ room
    · rw [call_fits s room data hs hl] at h
      split at h
      · cases h
      · cases h; exact get_same s _ _ _
    · rw [call_long s room data hs (by omega)] at h; cases h

end Fetched

theorem name_size {d : Digest} (h0 : ¬ d.size_bytes < 0) : d.size_bytes.toNatClampNeg = d.size_bytes.toUInt64.toNat := by
  have h1 : 0 ≤ d.size_bytes.toInt := by simpa using Int64.le_iff_toInt_le.mp (Int64.not_lt.mp h0)
  have h3 : d.size_bytes.toInt = d.size_bytes.toUInt64.toBitVec.toInt := rfl
  rw [BitVec.toInt_eq_toNat_cond] at h3
  have h4 : d.size_bytes.toUInt64.toBitVec.toNat = d.size_bytes.toUInt64.toNat := rfl
  have h5 := d.size_bytes.toUInt64.toNat_lt
  simp only [Int64.toNatClampNeg]
  split at h3 <;> omega

theorem is_taken_iff (d : Digest) (sent : sent_bytes) : is_taken d sent = decide (sent.size ≤ Shards.most (blobKey d)) := by
  by_cases h : sent.size ≤ Shards.most (blobKey d) <;> simp [is_taken, answer, Shards.fits, h]

#property prop_what_is_taken_for_a_blob_is_no_longer_than_its_name_says by
  intro d sent
  have key : is_taken d sent = true →
      ¬ sent.size > UInt64.toNat (if d.size_bytes < 0 then 0 else d.size_bytes.toUInt64) := by
    rw [is_taken_iff, decide_eq_true_eq, most_blob]
    intro h
    by_cases h0 : d.size_bytes < 0
    · have h1 : d.size_bytes.toNatClampNeg = 0 := by
        have := Int64.lt_iff_toInt_lt.mp h0
        simp only [Int64.toNatClampNeg, Int64.toInt_zero] at *; omega
      rw [h1, ite_self] at h; rw [if_pos h0]; simpa using h
    · rw [if_neg h0]
      have := name_size h0
      by_cases hm : d.size_bytes > MAX_CAS_BLOB_SIZE_BYTES
      · rw [if_pos hm] at h; omega
      · rw [if_neg hm] at h; omega
  cases ht : is_taken d sent
  · simp [prop_what_is_taken_for_a_blob_is_no_longer_than_its_name_says, ht]
  · have := key ht
    simp [prop_what_is_taken_for_a_blob_is_no_longer_than_its_name_says, ht, are_more_than]
    exact Nat.not_lt.mp this

#property prop_a_blob_of_the_size_in_its_name_is_taken by
  intro d sent
  simp only [prop_a_blob_of_the_size_in_its_name_is_taken]
  split
  · rfl
  rename_i hc
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_false] at hc
  obtain ⟨⟨h0, hm⟩, hs⟩ := hc
  have hs : sent.size = d.size_bytes.toUInt64.toNat := by simp [are] at hs; exact hs
  have : is_taken d sent = true := by
    rw [is_taken_iff, decide_eq_true_eq, most_blob, if_neg hm, name_size h0, hs]; exact Nat.le_refl _
  simpa using this

#property prop_a_call_for_a_result_stays_in_its_room by
  intro s room
  have h := most_held s room.toNat
  have hf : FIRST_ROOM.toNat = 65535 := rfl
  have h' : (call s room.toNat).2.most ≤ UInt64.toNat (if room > FIRST_ROOM then room else FIRST_ROOM) := by
    by_cases hr : room > FIRST_ROOM
    · have := UInt64.lt_iff_toNat_lt.mp hr
      rw [if_pos hr]; omega
    · have := mt UInt64.lt_iff_toNat_lt.mpr hr
      rw [if_neg hr]; omega
  simpa [prop_a_call_for_a_result_stays_in_its_room, holds_at_most] using h'

#property prop_a_call_that_gives_up_asks_for_more_room by
  intro s room
  simp only [prop_a_call_that_gives_up_asks_for_more_room, asks_for_room, asks_for_more_than]
  cases h : (call s room.toNat).1 with
  | ok r => simp [Except.toBool]
  | error need => have := gives_up_for_more s room.toNat need h; simp [Except.toBool, this]

/-- What a call asks for that gives up. -/
theorem asks_for (s : OnShards) (room need : Nat) (h : (call s room).1 = .error need) :
    ∃ data, s.result = some data ∧
      (room < data.size ∧ need = data.size ∨ data.size ≤ room ∧ need = ActionCache.roomFor (ActionCache.find (some data))) := by
  cases hs : s.result with
  | none => rw [call_none s room hs] at h; cases h
  | some data =>
    refine ⟨data, rfl, ?_⟩
    by_cases hl : data.size ≤ room
    · rw [call_fits s room data hs hl] at h
      split at h
      · cases h; exact .inr ⟨hl, rfl⟩
      · cases h
    · rw [call_long s room data hs (by omega)] at h; cases h; exact .inl ⟨by omega, rfl⟩

#property prop_a_call_that_gives_up_asks_for_what_it_needs by
  intro s room
  cases h : (call s room.toNat).1 with
  | ok r =>
    have : asks_for_room s room = false := by simp [asks_for_room, h, Except.toBool]
    simp [prop_a_call_that_gives_up_asks_for_what_it_needs, this]
  | error need =>
    have hm := gives_up_for_more s _ _ h
    obtain ⟨data, hs, hn⟩ := asks_for s _ _ h
    rcases hn with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · have h1 : is_result_longer_than s room = true := by simp [is_result_longer_than, hs, hl]
      have h2 : asks_for_the_result s room = true := by simp [asks_for_the_result, h, hs]
      simp [prop_a_call_that_gives_up_asks_for_what_it_needs, h1, h2]
    · rcases find_some data with hf | ⟨blobs, hf⟩
      · rw [hf] at hm; exact absurd hm (Nat.not_lt_zero _)
      · have h1 : is_result_longer_than s room = false := by simp [is_result_longer_than, hs, hl]
        have h2 : asks_for_the_result_and_a_tree s room = true := by
          rw [hf] at h; simp [asks_for_the_result_and_a_tree, h, hs, hf, ActionCache.roomFor]
        simp [prop_a_call_that_gives_up_asks_for_what_it_needs, h1, h2]

theorem answered_after_two (s : OnShards) (room : Nat) : answeredAfter s room 2 = true := by
  cases hs : s.result with
  | none => exact answeredAfter_of_answered _ _ _ (by rw [call_none s _ hs]; rfl)
  | some data =>
    by_cases hl : data.size ≤ room
    · by_cases hr : ActionCache.roomFor (ActionCache.find (some data)) ≤ room
      · exact answeredAfter_of_answered _ _ _ (answered s _ data hs hl hr)
      · rw [answeredAfter, call_fits s _ data hs hl, if_pos (Nat.lt_of_not_le hr)]
        exact answeredAfter_of_answered _ _ _ (answered s _ data hs (size_le_roomFor data room (by omega)) (Nat.le_refl _))
    · rw [answeredAfter, call_long s _ data hs (by omega)]
      exact answered_once_more s _ data hs (Nat.le_refl _)

theorem begins_asking {α : Type} {size : Nat} (h : Room.firstWindow < size) : (Room.begin false size : Room.Turn α) = .ask size := by
  have h1 : ¬ size ≤ Room.firstWindow := by omega
  have h2 : size ≠ 0 := by omega
  simp [Room.begin, Room.needs, h1, h2]

/-- A turn of work comes after a turn that asked for as much, unless it is with what each call has. -/
theorem work_was_asked_for (s : OnShards) (n size : Nat) (h : turn s n = .work size) (hs : Room.firstWindow < size) :
    ∃ m, n = m + 1 ∧ turn s m = .ask size := by
  have begun {α : Type} {left : Bool} {k : Nat} (h : (Room.begin left k : Room.Turn α) = .work size) : False := by
    cases left with
    | true => simp [Room.begin] at h
    | false =>
      by_cases hk : Room.firstWindow < k
      · rw [begins_asking hk] at h; cases h
      · rw [Room.begin] at h
        simp only [Bool.false_eq_true, if_false] at h
        split at h
        · injection h with h; omega
        · cases h
  induction n with
  | zero => exact (begun h).elim
  | succ n ih =>
    refine ⟨n, rfl, ?_⟩
    rw [turn] at h
    cases ht : turn s n with
    | ask k => rw [ht] at h; simp [Room.asked] at h; rw [h]
    | work k =>
      rw [ht] at h
      cases hc : (call s k).1 with
      | ok a => simp [hc, Room.worked] at h
      | error more => simp only [hc, Room.worked] at h; exact (begun h).elim
    | answer a => rw [ht] at h; cases h
    | refused => rw [ht] at h; cases h
    | left => rw [ht] at h; cases h

#property prop_a_call_works_with_no_more_than_it_asked_for by
  intro s n
  simp only [prop_a_call_works_with_no_more_than_it_asked_for]
  cases hw : works_with_more_than s n FIRST_ROOM with
  | false => simp
  | true =>
    unfold works_with_more_than at hw
    split at hw
    · rename_i size ht
      have hs : Room.firstWindow < size := by simpa [FIRST_ROOM, Room.firstWindow] using hw
      obtain ⟨m, hn, hm⟩ := work_was_asked_for s _ size ht hs
      have h0 : 0 < n := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
      have h1 : (n - 1).toNat = m := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
      have h2 : turn s (m + 1) = .work size := by rw [← hn]; exact ht
      have h3 : asks_for_what_it_works_with_next s (n - 1) = true := by
        simp [asks_for_what_it_works_with_next, h1, hm, h2]
      simp [h0, h3]
    · cases hw

#property prop_a_call_that_gets_no_room_ends by
  intro size
  rfl

#property prop_a_call_whose_client_has_left_ends by
  intro size
  rfl

#property prop_a_call_for_a_result_asks_for_room_twice_at_most by
  intro s
  have h0 : turn s 0 = .work Room.firstWindow := by simp [turn, Room.begin, Room.needs]
  have h := answered_after_two s Room.firstWindow
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  have key : is_answered s = true ∧ times_asked s ≤ 2 := by
    cases h1 : (call s Room.firstWindow).1 with
    | ok a => simp [is_answered, times_asked, hr, turn, h0, h1, Room.worked, show Room.begin false Room.firstWindow =
        (.work Room.firstWindow : Room.Turn (rpc_code × ByteArray)) from h0]
    | error n =>
      have hn := gives_up_for_more s _ _ h1
      cases h2 : (call s n).1 with
      | ok a => simp [is_answered, times_asked, hr, turn, h1, h2, Room.worked, Room.asked, begins_asking hn, show Room.begin false
          Room.firstWindow = (.work Room.firstWindow : Room.Turn (rpc_code × ByteArray)) from h0]
      | error m =>
        have hm := gives_up_for_more s _ _ h2
        simp only [answeredAfter, h1, h2] at h
        cases h3 : (call s m).1 with
        | error _ => rw [h3] at h; cases h
        | ok a => simp [is_answered, times_asked, hr, turn, h1, h2, h3, Room.worked, Room.asked, begins_asking hn,
            begins_asking (Nat.lt_trans hn hm), show Room.begin false
            Room.firstWindow = (.work Room.firstWindow : Room.Turn (rpc_code × ByteArray)) from h0]
  simpa [prop_a_call_for_a_result_asks_for_room_twice_at_most] using key

#property prop_the_answer_does_not_depend_on_the_room by
  intro s room
  simp only [prop_the_answer_does_not_depend_on_the_room, asks_for_room, is_usual_answer]
  cases h : (call s room.toNat).1 with
  | error need => simp [Except.toBool]
  | ok r => simp [Except.toBool, usual_answer s room.toNat r h]

/-- If a call is answered, then as it would be without any limit. -/
theorem answer_is_usual (s : OnShards) (n : Nat) (a : rpc_code × ByteArray) (h : turn s n = .answer a) :
    a = ((ActionCache.get (blob? s) (hasAll s) (ActionCache.find s.result)).run {}).1 := by
  have begun {left : Bool} {k : Nat} (h : (Room.begin left k : Room.Turn (rpc_code × ByteArray)) = .answer a) : False := by
    unfold Room.begin at h
    split at h
    · cases h
    · split at h <;> cases h
  induction n with
  | zero => exact (begun h).elim
  | succ n ih =>
    rw [turn] at h
    cases ht : turn s n with
    | ask k => rw [ht] at h; simp [Room.asked] at h
    | work k =>
      rw [ht] at h
      cases hc : (call s k).1 with
      | ok b => simp only [hc, Room.worked, Room.Turn.answer.injEq] at h; subst h; exact usual_answer s k _ hc
      | error more => simp only [hc, Room.worked] at h; exact (begun h).elim
    | answer b => rw [ht] at h; exact ih (ht.trans h)
    | refused => rw [ht] at h; cases h
    | left => rw [ht] at h; cases h

#property prop_Execute_answers_with_what_GetActionResult_gives by
  intro s
  have h : is_answered s = true ∧ times_asked s ≤ 2 := by
    simpa [prop_a_call_for_a_result_asks_for_room_twice_at_most] using prop_a_call_for_a_result_asks_for_room_twice_at_most.holds s
  have h := h.1
  unfold is_answered at h
  split at h
  · rename_i a ht
    have ha := answer_is_usual s 5 a ht
    have hc : ActionCache.cached (turn s 5) = given s := by rw [ht, given, ha]; rfl
    simp [prop_Execute_answers_with_what_GetActionResult_gives, is_answered_as_given, hc]
  · cases h

#property prop_Execute_runs_an_action_without_room_for_its_result by
  intro size
  rfl
