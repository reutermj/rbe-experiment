module

public import CStyle
public import model.service.Execution
public import model.service.ActionCache.Proofs
public import model.service.Cas.Proofs
import Std.Tactic.Do

/-! What `Execute` does, case by case. The properties are proved from this. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- The action that a request names, if it can be read. -/
def requested (cas : blob_map) (q : ExecuteRequest) : action_message :=
  action_of (read_whole cas q.action_digest default).2

theorem GetActionResult_other (ac : action_map) (cas : blob_map) (d : Digest) (r : ActionResult)
    (q : GetActionResultRequest) (x : ActionResult) (h : ¬d = q.action_digest) :
    GetActionResult (action_map_put ac d r) cas q x = GetActionResult ac cas q x := by
  simp [GetActionResult_eq, action_map_put, Ne.symm h]

theorem Execute_eq (ac : action_map) (cas : blob_map) (q : ExecuteRequest) (o : execution_outcome) (r : Bool) :
    Execute ac cas q o r =
      let s := execute_start ac cas q false
      if s.2 = true then
        let f := execute_finish ac q (requested cas q).do_not_cache o
        (f.1, f.2, true)
      else (s.1, ac, false) := by
  simp only [Execute, requested]
  cases h : (execute_start ac cas q false).2 <;> simp

theorem finish_eq (ac : action_map) (q : ExecuteRequest) (no : Bool) (o : execution_outcome) :
    execute_finish ac q no o =
      ({ (default : ExecuteResponse) with status := o.status, result := o.result },
        if o.status = RPC_OK ∧ o.exit_code = 0 ∧ no = false then
          action_map_put ac q.action_digest o.result else ac) := by
  have hz : (⟨0⟩ : Int32) = 0 := rfl
  by_cases h1 : o.status = RPC_OK <;> by_cases h2 : o.exit_code = 0 <;> cases no <;>
    simp [execute_finish, h1, h2, hz, result_copy, UpdateActionResult_eq] <;>
    first | rfl | exact ⟨rfl, rfl⟩

/-- What comes before a run: an action to run has all it needs, and any other answer is from the cache,
or an error that names a missing blob if there is one. -/
structure Started (ac : action_map) (cas : blob_map) (q : ExecuteRequest) (s : ExecuteResponse × Bool) :
    Prop where
  runs : s.2 = true → cas_has cas q.action_digest = true ∧ (requested cas q).valid = true ∧
    cas_has cas (requested cas q).command_digest = true ∧
    (inputs_check cas (requested cas q).input_root_digest default 0).1 = INPUTS_COMPLETE
  timeout : s.2 = true ∨ s.1.status = RPC_OK → (requested cas q).has_timeout = true →
    (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS
  cached : s.1.cached_result = true →
    s.2 = false ∧ q.skip_cache_lookup = false ∧ (requested cas q).do_not_cache = false
  result : s.1.cached_result = true →
    GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) default
      = (RPC_OK, s.1.result)
  ok : s.2 = false → s.1.status = RPC_OK → s.1.cached_result = true
  missing : s.2 = false → s.1.has_missing = (s.1.status == RPC_FAILED_PRECONDITION)
  sure : cas_has cas q.action_digest = true → (requested cas q).valid = true →
    ((requested cas q).has_timeout = true →
      0 ≤ (requested cas q).timeout_seconds ∧ (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS) →
    cas_has cas (requested cas q).command_digest = true →
    (inputs_check cas (requested cas q).input_root_digest default 0).1 = INPUTS_COMPLETE →
    s.2 = true ∨ (q.skip_cache_lookup = false ∧ (requested cas q).do_not_cache = false ∧
      ∃ x, (GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) x).1
        = RPC_OK)
  named : s.1.has_missing = true → cas_has cas s.1.missing = false

/-- What a digest says as a directory. -/
def directoryAt (cas : blob_map) (d : Digest) : directory_message := directory_of (read_whole cas d default).2

/-- A directory of an action's inputs that can be read, with all its files. `Q` holds of those in it. -/
def Usable (cas : blob_map) (Q : Digest → Prop) (d : Digest) : Prop :=
  cas_has cas d = true ∧ (directoryAt cas d).valid = true ∧
  (∀ j : Nat, j < (directoryAt cas d).n_files.toNat → cas_has cas (directoryAt cas d).files[j]! = true) ∧
  ∀ j : Nat, j < (directoryAt cas d).n_directories.toNat → Q (directoryAt cas d).directories[j]!

/-- One of the first `n` of a queue. -/
def Queued (queue : Array Digest) (n : Nat) (d : Digest) : Prop := ∃ k, k < n ∧ queue[k]! = d

/-- The sum of the first `n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ j, j < n → f j = g j) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, h n (Nat.lt_succ_self n), ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

theorem count_le_sum {f : Nat → Nat} {n : Nat} (h : ∀ j, j < n → 1 ≤ f j) : n ≤ sumTo f n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    simp only [sumTo]
    omega

/-- All below `d` can be read, and that is `n` directories, `d` too. -/
inductive Tree (cas : blob_map) : Digest → Nat → Prop where
  | mk {d : Digest} (f : Nat → Nat) : Usable cas (fun _ => True) d →
    (∀ j, j < (directoryAt cas d).n_directories.toNat → Tree cas (directoryAt cas d).directories[j]! (f j)) →
    Tree cas d (1 + sumTo f (directoryAt cas d).n_directories.toNat)

theorem Tree.unique {cas : blob_map} {d : Digest} {n m : Nat} (h : Tree cas d n) (h' : Tree cas d m) : n = m := by
  induction h generalizing m with
  | mk f _ _ ih =>
    cases h' with
    | mk g _ hg => rw [sumTo_congr fun j hj => ih j hj (hg j hj)]

theorem Tree.pos {cas : blob_map} {d : Digest} {n : Nat} (h : Tree cas d n) : 1 ≤ n := by cases h; omega

open Classical in
/-- How many directories are below `d`, if all can be read. -/
noncomputable def treeSize (cas : blob_map) (d : Digest) : Nat := if h : ∃ n, Tree cas d n then h.choose else 0

theorem Tree.size {cas : blob_map} {d : Digest} {n : Nat} (h : Tree cas d n) : treeSize cas d = n := by
  have hn : ∃ n, Tree cas d n := ⟨n, h⟩
  rw [treeSize, dite_eq_left hn]
  exact hn.choose_spec.unique h

/-- A tree that the walk has room for. -/
def Fits (cas : blob_map) (root : Digest) : Prop := ∃ n, Tree cas root n ∧ n ≤ 100000

/-- The trees from `i` on in a queue: there are such, and how many directories they have. -/
def Rest (cas : blob_map) (queue : Array Digest) (queued i n : Nat) : Prop :=
  (∀ k, i ≤ k → k < queued → ∃ m, Tree cas queue[k]! m) ∧
    i + sumTo (fun k => treeSize cas queue[i + k]!) (queued - i) = n

theorem sumTo_shift (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih]; simp only [sumTo]; omega

theorem sumTo_append (f : Nat → Nat) (n m : Nat) : sumTo f (n + m) = sumTo f n + sumTo (fun k => f (n + k)) m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => rw [← Nat.add_assoc, sumTo, ih]; simp only [sumTo]; omega

/-- The directories below `root`, and itself. -/
inductive Below (cas : blob_map) (root : Digest) : Digest → Prop where
  | root : Below cas root root
  | step {d : Digest} (j : Nat) : Below cas root d → cas_has cas d = true →
    j < (directoryAt cas d).n_directories.toNat → Below cas root (directoryAt cas d).directories[j]!

/-- One of them, or a file in one that can be read. -/
def Refers (cas : blob_map) (root m : Digest) : Prop := Below cas root m ∨
  ∃ d, Below cas root d ∧ cas_has cas d = true ∧
    ∃ j, j < (directoryAt cas d).n_files.toNat ∧ (directoryAt cas d).files[j]! = m

theorem Below.flat {cas : blob_map} {root d : Digest} (h : Below cas root d)
    (hf : cas_has cas root = true → (directoryAt cas root).n_directories = 0) : d = root := by
  induction h with
  | root => rfl
  | step j _ hc hj ih => subst ih; simp [hf hc] at hj

/-- Where the walk is: the first `i` of the queue were read, and what is in them is queued. -/
structure Walk (cas : blob_map) (root : Digest) (queue : Array Digest) (queued i : Nat) : Prop where
  rest : ∀ n, Tree cas root n → Rest cas queue queued i n
  sooner : i ≤ queued
  below : ∀ k, k < queued → Below cas root queue[k]!
  size : queue.size = 100000
  bound : queued ≤ 100000
  root : Queued queue queued root
  read : ∀ k, k < i → Usable cas (fun d => ∃ l, k < l ∧ l < queued ∧ queue[l]! = d) queue[k]!

/-- Where the walk is once it has queued the first `j` directories of `d`. -/
structure Queueing (queue₀ queue : Array Digest) (d : directory_message) (queued₀ queued j : Nat) : Prop where
  size : queue.size = 100000
  count : queued = queued₀ + j
  bound : queued₀ + d.n_directories.toNat ≤ 100000
  most : j ≤ d.n_directories.toNat
  old : ∀ k, k < queued₀ → queue[k]! = queue₀[k]!
  new : ∀ k, k < j → queue[queued₀ + k]! = d.directories[k]!

theorem Queueing.next {q₀ q : Array Digest} {d : directory_message} {n₀ n j : Nat}
    (h : Queueing q₀ q d n₀ n j) (hj : j < d.n_directories.toNat) :
    Queueing q₀ (q.modify n fun _ => d.directories[j]!) d n₀ (n + 1) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have get (k : Nat) (hk : k < 100000) :
      (q.modify n fun _ => d.directories[j]!)[k]! = if n = k then d.directories[j]! else q[k]! := by
    rw [getElem!_pos _ k (by simpa [h1] using hk), getElem!_pos q k (by omega), Array.getElem_modify]
  refine ⟨by simpa using h1, by omega, h3, hj, fun k hk => ?_, fun k hk => ?_⟩
  · rw [get k (by omega), ite_eq_right (by omega), h5 k hk]
  · rw [get _ (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by omega), hkj]
    · rw [ite_eq_right (by omega), h6 k (by omega)]

theorem Walk.queueing {cas : blob_map} {root : Digest} {q : Array Digest} {n i : Nat} (h : Walk cas root q n i)
    (d : directory_message) (hd : d.n_directories.toNat ≤ 100000 - n) : Queueing q q d n n 0 :=
  ⟨h.size, rfl, by have := h.bound; omega, by omega, fun _ _ => rfl, fun _ hk => by omega⟩

/-- What is next in the queue can be read if all is, and there is room for what is in it. -/
theorem Walk.usable {cas : blob_map} {root : Digest} {q : Array Digest} {n i : Nat} (h : Walk cas root q n i)
    (hf : Fits cas root) (hi : i < n) :
    Usable cas (fun _ => True) q[i]! ∧ (directoryAt cas q[i]!).n_directories.toNat ≤ 100000 - n := by
  obtain ⟨m, hm, hle⟩ := hf
  obtain ⟨ht, hs⟩ := h.rest m hm
  have hn : 1 + (n - i - 1) ≤ sumTo (fun k => treeSize cas q[i + k]!) (n - i) := by
    have := count_le_sum (f := fun k => treeSize cas q[i + k]!) (n := n - i) fun k hk => by
      obtain ⟨_, h⟩ := ht (i + k) (by omega) (by omega)
      rw [h.size]; exact h.pos
    omega
  obtain ⟨w, hw⟩ := ht i (Nat.le_refl i) hi
  have hz := hw.size
  cases hw with
  | mk f hu hc =>
    refine ⟨hu, ?_⟩
    have h1 := count_le_sum fun j hj => (hc j hj).pos
    obtain ⟨r, hr⟩ : ∃ r, n - i = r + 1 := ⟨n - i - 1, by omega⟩
    have h2 := count_le_sum (f := fun k => treeSize cas q[i + (k + 1)]!) (n := r) fun k hk => by
      obtain ⟨_, h⟩ := ht (i + (k + 1)) (by omega) (by omega)
      rw [h.size]; exact h.pos
    rw [hr, sumTo_shift] at hs
    simp only [Nat.add_zero] at hs
    omega

theorem Rest.next {cas : blob_map} {q₀ q : Array Digest} {n₀ n i m : Nat} (h : Rest cas q₀ n₀ i m) (hi : i < n₀)
    (hq : Queueing q₀ q (directoryAt cas q₀[i]!) n₀ n (directoryAt cas q₀[i]!).n_directories.toNat) :
    Rest cas q n (i + 1) m := by
  obtain ⟨ht, hs⟩ := h
  have hn := hq.count
  obtain ⟨w, hw⟩ := ht i (Nat.le_refl i) hi
  have hz := hw.size
  cases hw with
  | mk f _ hc =>
    constructor
    · intro k h1 h2
      by_cases hk : k < n₀
      · rw [hq.old k hk]; exact ht k (by omega) hk
      · have := hq.new (k - n₀) (by omega)
        rw [show n₀ + (k - n₀) = k by omega] at this
        rw [this]; exact ⟨_, hc _ (by omega)⟩
    · obtain ⟨r, hr⟩ : ∃ r, n₀ - i = r + 1 := ⟨n₀ - i - 1, by omega⟩
      rw [hr, sumTo_shift] at hs
      rw [show n - (i + 1) = r + (directoryAt cas q₀[i]!).n_directories.toNat by omega, sumTo_append]
      have e1 : sumTo (fun k => treeSize cas q[i + 1 + k]!) r = sumTo (fun k => treeSize cas q₀[i + (k + 1)]!) r :=
        sumTo_congr fun k hk => by
          rw [show i + (k + 1) = i + 1 + k by omega, hq.old _ (by omega)]
      have e2 : sumTo (fun k => treeSize cas q[i + 1 + (r + k)]!) (directoryAt cas q₀[i]!).n_directories.toNat =
          sumTo f (directoryAt cas q₀[i]!).n_directories.toNat :=
        sumTo_congr fun k hk => by
          rw [show i + 1 + (r + k) = n₀ + k by omega, hq.new k hk, (hc k hk).size]
      rw [e1, e2]
      simp only [Nat.add_zero] at hs
      omega

theorem Walk.next {cas : blob_map} {root : Digest} {q₀ q : Array Digest} {n₀ n i : Nat}
    (h : Walk cas root q₀ n₀ i) (hi : i < n₀) (hc : cas_has cas q₀[i]! = true)
    (hv : (directoryAt cas q₀[i]!).valid = true)
    (hf : ∀ j : Nat, j < (directoryAt cas q₀[i]!).n_files.toNat →
      cas_has cas (directoryAt cas q₀[i]!).files[j]! = true)
    (hq : Queueing q₀ q (directoryAt cas q₀[i]!) n₀ n (directoryAt cas q₀[i]!).n_directories.toNat) :
    Walk cas root q n (i + 1) := by
  have hn := hq.count
  have hb := hq.bound
  refine ⟨fun m hm => (h.rest m hm).next hi hq, by omega, fun k hk => ?_, hq.size, by omega, ?_, fun k hk => ?_⟩
  · by_cases h1 : k < n₀
    · rw [hq.old k h1]; exact h.below k h1
    · have := hq.new (k - n₀) (by omega)
      rw [show n₀ + (k - n₀) = k by omega] at this
      rw [this]; exact .step _ (h.below i hi) hc (by omega)
  · obtain ⟨k, hk, e⟩ := h.root
    exact ⟨k, by omega, by rw [hq.old k hk, e]⟩
  rw [hq.old k (by omega)]
  by_cases hki : k = i
  · subst hki
    exact ⟨hc, hv, hf, fun j hj => ⟨n₀ + j, by omega, by omega, hq.new j hj⟩⟩
  · obtain ⟨a, b, c, e⟩ := h.read k (by omega)
    refine ⟨a, b, c, fun j hj => ?_⟩
    obtain ⟨l, h1, h2, e⟩ := e j hj
    exact ⟨l, h1, by omega, by rw [hq.old l h2, e]⟩

/-- When all of the queue is read, each in it has a tree: what is in it comes later. -/
theorem Walk.trees {cas : blob_map} {root : Digest} {q : Array Digest} {n : Nat} (h : Walk cas root q n n)
    (r k : Nat) (hk : k < n) (hr : n ≤ k + r) : ∃ m, Tree cas q[k]! m := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    obtain ⟨a, b, c, e⟩ := h.read k hk
    refine ⟨_, .mk (fun j => treeSize cas (directoryAt cas q[k]!).directories[j]!) ⟨a, b, c, fun _ _ => trivial⟩
      fun j hj => ?_⟩
    obtain ⟨l, h1, h2, e⟩ := e j hj
    obtain ⟨m, hm⟩ := ih l h2 (by omega)
    rw [← e, hm.size]
    exact hm

/-- What the walk finds: a digest it calls missing is, and belongs to the inputs, and it calls the inputs complete just if all that
is below the root can be read and is not too much. Then it has the count. -/
def Found (cas : blob_map) (root : Digest) (x : inputs_status × Digest × uint32_t) : Prop :=
  (x.1 = INPUTS_MISSING → cas_has cas x.2.1 = false ∧ Refers cas root x.2.1) ∧
  (x.1 = INPUTS_COMPLETE → Tree cas root x.2.2.toNat ∧ x.2.2.toNat ≤ 100000) ∧
  (Fits cas root → x.1 = INPUTS_COMPLETE)

theorem Walk.done {cas : blob_map} {root : Digest} {q : Array Digest} {n : uint32_t} {i : Nat}
    (h : Walk cas root q n.toNat i) (hi : n.toNat ≤ i) (d : Digest) : Found cas root (INPUTS_COMPLETE, d, n) := by
  obtain rfl := Nat.le_antisymm h.sooner hi
  refine ⟨fun h => by simp [INPUTS_MISSING, INPUTS_COMPLETE] at h, fun _ => ⟨?_, h.bound⟩, fun _ => rfl⟩
  obtain ⟨k, hk, e⟩ := h.root
  obtain ⟨m, hm⟩ := h.trees n.toNat k hk (by omega)
  rw [e] at hm
  have := (h.rest m hm).2
  simp only [Nat.sub_self, sumTo, Nat.add_zero] at this
  rwa [this]

/-- The walk stops early only at something that is missing or malformed, or if there is no room. -/
theorem Walk.missing {cas : blob_map} {root d : Digest} {q : Array Digest} {n i : Nat} (h : Walk cas root q n i)
    (hi : i < n) (hd : cas_has cas d = false)
    (hq : q[i]! = d ∨ ∃ j, j < (directoryAt cas q[i]!).n_files.toNat ∧ (directoryAt cas q[i]!).files[j]! = d ∧
      cas_has cas q[i]! = true)
    (c : uint32_t) : Found cas root (INPUTS_MISSING, d, c) := by
  refine ⟨fun _ => ⟨hd, ?_⟩, fun h => by simp [INPUTS_MISSING, INPUTS_COMPLETE] at h, fun hf => ?_⟩
  · rcases hq with rfl | ⟨j, hj, e, hc⟩
    · exact .inl (h.below i hi)
    · exact .inr ⟨_, h.below i hi, hc, j, hj, e⟩
  obtain ⟨⟨h1, -, h2, -⟩, -⟩ := h.usable hf hi
  rcases hq with rfl | ⟨j, hj, rfl, -⟩
  · simp [h1] at hd
  · simp [h2 j hj] at hd

theorem Walk.invalid {cas : blob_map} {root : Digest} {q : Array Digest} {n i : Nat} (h : Walk cas root q n i)
    (hi : i < n) (hd : (directoryAt cas q[i]!).valid = true → 100000 - n < (directoryAt cas q[i]!).n_directories.toNat)
    (d : Digest) (c : uint32_t) : Found cas root (INPUTS_INVALID, d, c) := by
  refine ⟨fun h => by simp [INPUTS_MISSING, INPUTS_INVALID] at h, fun h => by simp [INPUTS_COMPLETE, INPUTS_INVALID] at h,
    fun hf => ?_⟩
  obtain ⟨⟨-, h1, -, -⟩, h2⟩ := h.usable hf hi
  exact absurd (hd h1) (Nat.not_lt.mpr h2)

theorem Walk.start (cas : blob_map) (root : Digest) (q : Array Digest) (hs : q.size = 100000) :
    Walk cas root (q.modify 0 fun _ => root) 1 0 := by
  have h0 : (q.modify 0 fun _ => root)[0]! = root := by
    rw [getElem!_pos _ 0 (by simp [hs]), Array.getElem_modify]
    simp
  refine ⟨fun n hn => ⟨fun k _ hk => ?_, ?_⟩, by omega, fun k hk => ?_, by simpa using hs, by omega,
    ⟨0, by omega, h0⟩,
    fun _ h => by omega⟩
  · rw [show k = 0 by omega, h0]; exact ⟨n, hn⟩
  · simp [sumTo, h0, hn.size]
  · rw [show k = 0 by omega, h0]; exact .root

theorem directories_fit {n d : UInt32} (hn : n.toNat ≤ 100000) (h : d.toNat ≤ (100000 - n).toNat) :
    d.toNat ≤ 100000 - n.toNat := by
  rwa [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hn)] at h

theorem inputs_check_found (cas : blob_map) (root d : Digest) (c : uint32_t) :
    Found cas root (inputs_check cas root d c) := by
  generalize h : inputs_check cas root d c = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (100000 - s.2.2.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ Walk cas root s.2.2.2.1 s.2.2.2.2.1.toNat s.2.2.2.2.2.toNat⌝
    | .inr s => ⌜(∀ x, s.1 = some x → Found cas root x) ∧ (s.1 = none → ∀ d, Found cas root (INPUTS_COMPLETE, d, s.2.2.2.2.1))⌝
  case inv3 => exact fun s => ULift.up (2 ^ 32 - s.2.2.2.toNat)
  case inv4 =>
    rename_i directory _ _
    exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧
        ∀ j : Nat, j < s.2.2.2.toNat → cas_has cas directory.files[j]! = true⌝
    | .inr s => ⌜s.2.1 = cas ∧ (∀ x, s.1 = some x → Found cas root x) ∧
        (s.1 = none → ∀ j : Nat, j < directory.n_files.toNat → cas_has cas directory.files[j]! = true)⌝
  case inv5 => exact fun s => ULift.up (2 ^ 32 - s.2.2.toNat)
  case inv6 =>
    rename_i queue _ queued _ _ _ _ _ _ _ _ directory _ _ _ _ _ _ _ _ _ _
    exact ⇓ r => match r with
      | .inl t => ⌜Queueing queue t.1 directory queued.toNat t.2.1.toNat t.2.2.toNat⌝
      | .inr t => ⌜Queueing queue t.1 directory queued.toNat t.2.1.toNat directory.n_directories.toNat⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_INPUT_DIRECTORIES, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, read_whole_ok_iff] at *
  all_goals try grind [UInt32.toNat_lt]
  case vc1 =>
    rename_i hi hc _ _ hw
    obtain ⟨-, -, rfl, hw⟩ := hw
    exact hw.missing hi ‹_› (.inl rfl) _
  case vc2 =>
    rename_i hi _ _ hv hw
    obtain ⟨-, -, rfl, hw⟩ := hw
    exact hw.invalid hi (fun h => by rw [directoryAt, hv] at h; cases h) _ _
  case vc3 =>
    rename_i hi _ _ hc _ hw hj _ _ hm hs
    obtain ⟨-, -, rfl, hw⟩ := hw
    obtain ⟨-, -, e, -⟩ := hs
    rw [e] at hm
    exact ⟨e, hw.missing hi hm (.inr ⟨_, hj, rfl, hc⟩) _⟩
  case vc10 =>
    rename_i hi _ _ _ _ hw hd _
    obtain ⟨-, -, rfl, hw⟩ := hw
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hw.bound)] at hd
    exact hw.invalid hi (fun _ => hd) _ _
  case vc11 =>
    rename_i hj _ hq
    have h2 := hq.2.count
    have h3 := hq.2.bound
    have h4 := hq.2.most
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hq.2.next hj⟩
  case vc14 =>
    rename_i hj hq
    rw [Nat.le_antisymm hj hq.2.most]
    exact hq.2
  case vc15 =>
    rename_i hw hd _
    exact hw.2.2.2.queueing _ (directories_fit hw.2.2.2.bound hd)
  case vc16 =>
    rename_i hq hi _ _ hc hv hw hd hr
    obtain ⟨hm, -, rfl, hw⟩ := hw
    have := hw.bound
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hr.1, hw.next hi hc hv (hr.2.2 ‹_›) hq⟩
  case vc19 =>
    rename_i hi hw
    exact hw.2.2.2.done hi
  case vc20 => exact Walk.start cas root _ (by simp only [CHeapArray.zeros, Array.size_replicate])

theorem inputs_check_missing (cas : blob_map) (root d : Digest) (c : uint32_t) :
    (inputs_check cas root d c).1 = INPUTS_MISSING → cas_has cas (inputs_check cas root d c).2.1 = false :=
  fun h => ((inputs_check_found cas root d c).1 h).1

theorem execute_missing_eq (d : Digest) : execute_missing d =
    { (default : ExecuteResponse) with status := RPC_FAILED_PRECONDITION, has_missing := true, missing := d } := rfl

theorem execute_refused_eq (c : rpc_code) :
    execute_refused c = { (default : ExecuteResponse) with status := c } := rfl

theorem started (ac : action_map) (cas : blob_map) (q : ExecuteRequest) :
    Started ac cas q (execute_start ac cas q false) := by
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  have hd (d : Digest) := read_whole_ok_iff cas d default
  have hm := inputs_check_missing cas (requested cas q).input_root_digest default 0
  simp only [requested] at hm
  simp only [execute_start, execute_missing_eq, execute_refused_eq]
  have h1 : (default : ExecuteResponse).cached_result = false := rfl
  have h2 : (default : ExecuteResponse).has_missing = false := rfl
  repeat' split
  all_goals constructor
  all_goals simp_all [requested, RPC_OK, RPC_FAILED_PRECONDITION, RPC_INVALID_ARGUMENT]
  case ok => exact fun _ => rfl
  case missing => rfl
  case named => exact fun h => nomatch h
  case sure h =>
    intro a b
    rcases h.2 with h | h
    · exact absurd h (Int64.not_lt.mpr a)
    · exact absurd h (Int64.not_lt.mpr b)
  case sure h => exact fun _ _ => ⟨_, h⟩
  case result h => exact fun _ => Prod.ext h rfl

/-- Whether an action has no timeout, or one that we allow. -/
def Timely (a : action_message) : Prop :=
  a.has_timeout = true → 0 ≤ a.timeout_seconds ∧ a.timeout_seconds ≤ MAX_TIMEOUT_SECONDS

instance (a : action_message) : Decidable (Timely a) := inferInstanceAs (Decidable (_ → _))

theorem untimely_iff (a : action_message) :
    (a.has_timeout = true ∧ (a.timeout_seconds < 0 ∨ MAX_TIMEOUT_SECONDS < a.timeout_seconds)) ↔ ¬Timely a := by
  simp only [Timely, ← Int64.not_le]
  grind

/-- What is cached for the action of a request. -/
def cachedFor (ac : action_map) (cas : blob_map) (q : ExecuteRequest) : rpc_code × ActionResult :=
  GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) default

/-- `execute_start`, without what a C function needs. -/
theorem execute_start_eq (ac : action_map) (cas : blob_map) (q : ExecuteRequest) :
    execute_start ac cas q false =
      let a := requested cas q
      let inputs := inputs_check cas a.input_root_digest default 0
      if cas_has cas q.action_digest = false then (execute_missing q.action_digest, false)
      else if a.valid = false ∨ ¬Timely a then (execute_refused RPC_INVALID_ARGUMENT, false)
      else if q.skip_cache_lookup = false ∧ a.do_not_cache = false ∧ (cachedFor ac cas q).1 = RPC_OK then
        ({ (default : ExecuteResponse) with cached_result := true, result := (cachedFor ac cas q).2 }, false)
      else if cas_has cas a.command_digest = false then (execute_missing a.command_digest, false)
      else if inputs.1 = INPUTS_MISSING then (execute_missing inputs.2.1, false)
      else if inputs.1 = INPUTS_COMPLETE then (execute_refused RPC_OK, true)
      else (execute_refused RPC_INVALID_ARGUMENT, false) := by
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  have hd := read_whole_ok_iff cas q.action_digest default
  have hr : (default : ExecuteResponse).result = default := rfl
  have he : ((default : ExecuteResponse).modify_cached_result fun _ => true).result = default := rfl
  simp only [execute_start, requested, Timely, cachedFor]
  repeat' split
  all_goals simp_all
  case isFalse.isFalse.isFalse.isTrue.isTrue.isFalse => rfl
  rename_i h _
  intro a b
  rcases h.2 with h | h
  · exact absurd h (Int64.not_lt.mpr a)
  · exact absurd h (Int64.not_lt.mpr b)
