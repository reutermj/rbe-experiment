module

public import CStyle
public import spec.model.service.Execution
public import impl.proofs.spec.model.service.ActionCache
public import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do

/-! What `Execute` does, case by case. The properties are proved from this. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- The action that a request names, if it can be read. -/
def requested (cas : blob_map) (q : ExecuteRequest) : action_message :=
  action_of (Cas.read_whole cas q.action_digest default).2

/-- The command of that action, if it can be read. -/
def commanded (cas : blob_map) (q : ExecuteRequest) : command_message :=
  command_of (Cas.read_whole cas (requested cas q).command_digest default).2

theorem GetActionResult_other (ac : action_map) (cas : blob_map) (d : Digest) (r : ActionResult)
    (q : GetActionResultRequest) (x : ActionResult) (h : ¬d = q.action_digest) :
    ActionCache.GetActionResult (action_map_put ac d r) cas q x = ActionCache.GetActionResult ac cas q x := by
  simp [GetActionResult_eq, action_map_put, Ne.symm h]

theorem Execute_eq (ac : action_map) (cas : blob_map) (q : ExecuteRequest) (o : execution_outcome) (r : Bool) :
    Execution.Execute ac cas q o r =
      let s := Execution.start ac cas q false
      if s.2 = true then
        let f := Execution.finish ac q (requested cas q).do_not_cache o
        (f.1, f.2, true)
      else (s.1, ac, false) := by
  simp only [Execution.Execute, requested]
  cases h : (Execution.start ac cas q false).2 <;> simp

theorem finish_eq (ac : action_map) (q : ExecuteRequest) (no : Bool) (o : execution_outcome) :
    Execution.finish ac q no o =
      ({ (default : ExecuteResponse) with status := o.status, result := o.result },
        if o.status = RPC_OK ∧ o.exit_code = 0 ∧ no = false then
          action_map_put ac q.action_digest o.result else ac) := by
  have hz : (⟨0⟩ : Int32) = 0 := rfl
  by_cases h1 : o.status = RPC_OK <;> by_cases h2 : o.exit_code = 0 <;> cases no <;>
    simp [Execution.finish, h1, h2, hz, ActionResult.copy, UpdateActionResult_eq] <;>
    first | rfl | exact ⟨rfl, rfl⟩

/-- What comes before a run: an action to run has all it needs, and any other answer is from the cache, or an error that names a missing
blob if there is one. -/
structure Started (ac : action_map) (cas : blob_map) (q : ExecuteRequest) (s : ExecuteResponse × Bool) :
    Prop where
  runs : s.2 = true → Cas.has cas q.action_digest = true ∧ (requested cas q).valid = true ∧
    Cas.has cas (requested cas q).command_digest = true ∧ (commanded cas q).valid = true ∧
    (Inputs.check cas (requested cas q).input_root_digest default 0).1 = INPUTS_COMPLETE
  timeout : s.2 = true ∨ s.1.status = RPC_OK → (requested cas q).has_timeout = true →
    0 ≤ (requested cas q).timeout_seconds ∧ (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS
  cached : s.1.cached_result = true →
    s.2 = false ∧ q.skip_cache_lookup = false ∧ (requested cas q).do_not_cache = false
  result : s.1.cached_result = true →
    ActionCache.GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) default
      = (RPC_OK, s.1.result)
  ok : s.2 = false → s.1.status = RPC_OK → s.1.cached_result = true
  missing : s.2 = false → s.1.has_missing = (s.1.status == RPC_FAILED_PRECONDITION)
  sure : Cas.has cas q.action_digest = true → (requested cas q).valid = true →
    ((requested cas q).has_timeout = true →
      0 ≤ (requested cas q).timeout_seconds ∧ (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS) →
    Cas.has cas (requested cas q).command_digest = true → (commanded cas q).valid = true →
    (Inputs.check cas (requested cas q).input_root_digest default 0).1 = INPUTS_COMPLETE →
    s.2 = true ∨ (q.skip_cache_lookup = false ∧ (requested cas q).do_not_cache = false ∧
      ∃ x, (ActionCache.GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) x).1
        = RPC_OK)
  named : s.1.has_missing = true → Cas.has cas s.1.missing = false

section
variable {Server : Type} [cas_server Server]

theorem read_ok_iff (cas : Server) (d : Digest) (x : Blob) (h : x = default) :
    (Cas.read_whole cas d x).1 = RPC_OK ↔ Cas.can_be_read cas d = true := by
  subst h; simp [Cas.can_be_read]

/-- What a digest says as a directory. -/
def directoryAt (cas : Server) (d : Digest) : directory_message := directory_of (Cas.read_whole cas d default).2

/-- The directories in one. -/
def childrenAt (cas : Server) (d : Digest) : List Digest :=
  (List.range (directoryAt cas d).n_directories.toNat).map fun j => (directoryAt cas d).directories[j]!

/-- Whether the first `n` files in a directory can be read. -/
def FilesThere (cas : Server) (d : Digest) (n : Nat) : Prop :=
  ∀ j, j < n → Cas.can_be_read cas (directoryAt cas d).files[j]! = true

/-- What comes of the walk: how it ends, and what is missing. -/
abbrev Outcome := inputs_status × Option Digest

/-- The walk, one directory at a time, with no limit: what comes of the directories still to read, and how many are found from there on. -/
inductive Run (cas : Server) : List Digest → Outcome → Nat → Prop where
  | done : Run cas [] (INPUTS_COMPLETE, none) 0
  | unreadable {d ds} : Cas.can_be_read cas d = false → Run cas (d :: ds) (INPUTS_MISSING, some d) (ds.length + 1)
  | malformed {d ds} : Cas.can_be_read cas d = true → (directoryAt cas d).valid = false →
    Run cas (d :: ds) (INPUTS_INVALID, none) (ds.length + 1)
  | file {d ds} (j : Nat) : Cas.can_be_read cas d = true → (directoryAt cas d).valid = true →
    j < (directoryAt cas d).n_files.toNat → FilesThere cas d j → Cas.can_be_read cas (directoryAt cas d).files[j]! = false →
    Run cas (d :: ds) (INPUTS_MISSING, some (directoryAt cas d).files[j]!) (ds.length + 1)
  | step {d ds o n} : Cas.can_be_read cas d = true → (directoryAt cas d).valid = true →
    FilesThere cas d (directoryAt cas d).n_files.toNat → Run cas (childrenAt cas d ++ ds) o n →
    Run cas (d :: ds) o (n + 1)

theorem Run.length {cas : Server} {ds : List Digest} {o : Outcome} {n : Nat} (h : Run cas ds o n) : ds.length ≤ n := by
  induction h <;> simp_all <;> omega

theorem Run.unique {cas : Server} {ds : List Digest} {o o' : Outcome} {n n' : Nat} (h : Run cas ds o n)
    (h' : Run cas ds o' n') : o = o' ∧ n = n' := by
  induction h generalizing o' n' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | unreadable h1 => cases h' <;> simp_all
  | malformed h1 h2 => cases h' <;> simp_all
  | file j h1 h2 h3 h4 h5 =>
    cases h' with
    | unreadable => simp_all
    | malformed => simp_all
    | file j' _ _ h3' h4' h5' =>
      obtain rfl : j = j' := by
        rcases Nat.lt_trichotomy j j' with h | h | h
        · have := h4' j h; simp_all
        · exact h
        · have := h4 j' h; simp_all
      exact ⟨rfl, rfl⟩
    | step _ _ hf => have := hf j h3; simp_all
  | step h1 h2 h3 _ ih =>
    cases h' with
    | unreadable => simp_all
    | malformed => simp_all
    | file j _ _ hj _ hn => have := h3 j hj; simp_all
    | step _ _ _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩

/-- Directories one after the other: what comes of the first ones if they are not complete, and of the others if they are. -/
theorem Run.append {cas : Server} {as : List Digest} {o : Outcome} {n : Nat} (h : Run cas as o n)
    (bs : List Digest) :
    (o.1 ≠ INPUTS_COMPLETE → Run cas (as ++ bs) o (n + bs.length)) ∧
    (o.1 = INPUTS_COMPLETE → o = (INPUTS_COMPLETE, none) ∧ ∀ o' m, Run cas bs o' m → Run cas (as ++ bs) o' (n + m)) := by
  have n1 : INPUTS_MISSING ≠ INPUTS_COMPLETE := by decide
  have n2 : INPUTS_INVALID ≠ INPUTS_COMPLETE := by decide
  have hl (d : Digest) (ds : List Digest) : ds.length + 1 + bs.length = (ds ++ bs).length + 1 := by simp; omega
  induction h with
  | done => exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, fun o' m h => by simpa using h⟩⟩
  | @unreadable d ds h1 => exact ⟨fun _ => by rw [hl d ds]; exact .unreadable h1, fun h => absurd h n1⟩
  | @malformed d ds h1 h2 => exact ⟨fun _ => by rw [hl d ds]; exact .malformed h1 h2, fun h => absurd h n2⟩
  | @file d ds j h1 h2 h3 h4 h5 => exact ⟨fun _ => by rw [hl d ds]; exact .file j h1 h2 h3 h4 h5, fun h => absurd h n1⟩
  | step h1 h2 h3 _ ih =>
    refine ⟨fun h => ?_, fun h => ⟨(ih.2 h).1, fun o' m h' => ?_⟩⟩
    · rw [Nat.add_right_comm]
      exact .step h1 h2 h3 (by simpa using ih.1 h)
    · rw [Nat.add_right_comm]
      exact .step h1 h2 h3 (by simpa using (ih.2 h).2 o' m h')

/-- If the walk of them all ends, that of the first ones does. -/
theorem Run.first {cas : Server} {ds : List Digest} {o : Outcome} {n : Nat} (h : Run cas ds o n)
    (as bs : List Digest) (e : ds = as ++ bs) : ∃ o' n', Run cas as o' n' ∧ n' ≤ n := by
  induction h generalizing as with
  | done => obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm; exact ⟨_, _, .done, Nat.le_refl _⟩
  | _ =>
    cases as with
    | nil => exact ⟨_, _, .done, Nat.zero_le _⟩
    | cons a as =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      first
      | exact ⟨_, _, .unreadable ‹_›, by simp⟩
      | exact ⟨_, _, .malformed ‹_› ‹_›, by simp⟩
      | exact ⟨_, _, .file _ ‹_› ‹_› ‹_› ‹_› ‹_›, by simp⟩
      | rename_i h1 h2 h3 _ ih
        obtain ⟨o', n', h, hn⟩ := ih _ (List.append_assoc ..).symm
        exact ⟨o', n' + 1, .step h1 h2 h3 h, by omega⟩

/-- What the walk gives, with its limit: what comes of `Run`, if it finds no more than that. -/
def Limited (cas : Server) (root before : Digest) (r : inputs_status × Digest × uint32_t) : Prop :=
  (∃ o, Run cas [root] o r.2.2.toNat ∧ r.2.2.toNat ≤ 100000 ∧ r.1 = o.1 ∧ r.2.1 = o.2.getD before) ∨
  (r = (INPUTS_INVALID, before, 100001) ∧ ∀ o n, Run cas [root] o n → 100000 < n)

/-- The directories to read, the next one first: the stack from its top. -/
def top (stack : Array Digest) (left : Nat) : List Digest := (List.range left).map fun k => stack[left - 1 - k]!

theorem top_succ (stack : Array Digest) (left : Nat) : top stack (left + 1) = stack[left]! :: top stack left := by
  simp only [top, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp]
  congr 1
  omega

/-- The walk after `i` directories, with `count` found: what comes of it comes of those still to read. -/
structure Walk (cas : Server) (root : Digest) (stack : Array Digest) (count i : Nat) : Prop where
  size : stack.size = 100000
  sooner : i ≤ count
  bound : count ≤ 100000
  runs : ∀ o n, Run cas [root] o n ↔ ∃ m, n = m + i ∧ Run cas (top stack (count - i)) o m

theorem Walk.start (cas : Server) (root : Digest) (q : Array Digest) (hs : q.size = 100000) :
    Walk cas root (q.modify 0 fun _ => root) 1 0 := by
  have h0 : (q.modify 0 fun _ => root)[0]! = root := by
    rw [getElem!_pos _ 0 (by simp [hs]), Array.getElem_modify]
    simp
  exact ⟨by simpa using hs, by omega, by omega, fun o n => by simp [top, h0]⟩

theorem Walk.next_is {cas : Server} {root : Digest} {q : Array Digest} {n i : Nat} (_ : Walk cas root q n i)
    (hi : i < n) : top q (n - i) = q[n - i - 1]! :: top q (n - i - 1) := by
  rw [← top_succ]; congr 1; omega

/-- The walk ends where `Run` does. -/
theorem Walk.ends {cas : Server} {root d : Digest} {q : Array Digest} {n : uint32_t} {i : Nat}
    (h : Walk cas root q n.toNat i) (hi : i < n.toNat) {o : Outcome}
    (hr : Run cas (q[n.toNat - i - 1]! :: top q (n.toNat - i - 1)) o ((top q (n.toNat - i - 1)).length + 1)) :
    Limited cas root d (o.1, o.2.getD d, n) := by
  refine .inl ⟨o, (h.runs _ _).mpr ⟨_, ?_, h.next_is hi ▸ hr⟩, h.bound, rfl, rfl⟩
  simp [top]; omega

theorem Walk.done {cas : Server} {root d : Digest} {q : Array Digest} {n : uint32_t} {i : Nat}
    (h : Walk cas root q n.toNat i) (hi : n.toNat ≤ i) : Limited cas root d (INPUTS_COMPLETE, d, n) := by
  obtain rfl := Nat.le_antisymm h.sooner hi
  exact .inl ⟨(INPUTS_COMPLETE, none), (h.runs _ _).mpr ⟨0, by simp, by simpa [top] using .done⟩, h.bound, rfl, rfl⟩

/-- What `Run` does with a directory that has all its files. -/
theorem Run.through {cas : Server} {d : Digest} {ds : List Digest} {o : Outcome} {n : Nat}
    (hc : Cas.can_be_read cas d = true) (hv : (directoryAt cas d).valid = true)
    (hf : FilesThere cas d (directoryAt cas d).n_files.toNat) :
    Run cas (d :: ds) o n ↔ ∃ m, n = m + 1 ∧ Run cas (childrenAt cas d ++ ds) o m := by
  constructor
  · intro h
    cases h with
    | unreadable => simp_all
    | malformed => simp_all
    | file j _ _ hj _ hn => have := hf j hj; simp_all
    | step _ _ _ h => exact ⟨_, rfl, h⟩
  · rintro ⟨m, rfl, h⟩
    exact .step hc hv hf h

theorem Walk.too_many {cas : Server} {root d : Digest} {q : Array Digest} {n i : Nat} (h : Walk cas root q n i)
    (hi : i < n) (hc : Cas.can_be_read cas q[n - i - 1]! = true) (hv : (directoryAt cas q[n - i - 1]!).valid = true)
    (hf : FilesThere cas q[n - i - 1]! (directoryAt cas q[n - i - 1]!).n_files.toNat)
    (hn : 100000 - n < (directoryAt cas q[n - i - 1]!).n_directories.toNat) :
    Limited cas root d (INPUTS_INVALID, d, 100001) := by
  refine .inr ⟨rfl, fun o k hr => ?_⟩
  obtain ⟨m, rfl, h1⟩ := (h.runs _ _).mp hr
  rw [h.next_is hi] at h1
  obtain ⟨m, rfl, h2⟩ := (Run.through hc hv hf).mp h1
  have := h2.length
  simp [childrenAt, top] at this
  omega

/-- The stack once the last `j` directories of `d` are on it, above the first `left` there. -/
structure Stacking (q₀ q : Array Digest) (d : directory_message) (left j : Nat) : Prop where
  size : q.size = 100000
  bound : left + d.n_directories.toNat ≤ 100000
  most : j ≤ d.n_directories.toNat
  old : ∀ k, k < left → q[k]! = q₀[k]!
  new : ∀ k, k < j → q[left + k]! = d.directories[d.n_directories.toNat - 1 - k]!

theorem Stacking.next {q₀ q : Array Digest} {d : directory_message} {left j : Nat} (h : Stacking q₀ q d left j)
    (hj : j < d.n_directories.toNat) :
    Stacking q₀ (q.modify (left + j) fun _ => d.directories[d.n_directories.toNat - 1 - j]!) d left (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have get (k : Nat) (hk : k < 100000) :
      (q.modify (left + j) fun _ => d.directories[d.n_directories.toNat - 1 - j]!)[k]! =
        if left + j = k then d.directories[d.n_directories.toNat - 1 - j]! else q[k]! := by
    rw [getElem!_pos _ k (by simpa [h1] using hk), getElem!_pos q k (by omega), Array.getElem_modify]
  refine ⟨by simpa using h1, h2, hj, fun k hk => ?_, fun k hk => ?_⟩
  · rw [get k (by omega), ite_eq_right (by omega), h4 k hk]
  · rw [get _ (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by omega), hkj]
    · rw [ite_eq_right (by omega), h5 k (by omega)]

theorem Stacking.top {cas : Server} {q₀ q : Array Digest} {d : Digest} {left : Nat}
    (h : Stacking q₀ q (directoryAt cas d) left (directoryAt cas d).n_directories.toNat) :
    top q (left + (directoryAt cas d).n_directories.toNat) = childrenAt cas d ++ _root_.top q₀ left := by
  rw [_root_.top, Nat.add_comm, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.mp hk
    have := h.new ((directoryAt cas d).n_directories.toNat - 1 - k) (by omega)
    rw [show (directoryAt cas d).n_directories.toNat - 1 - ((directoryAt cas d).n_directories.toNat - 1 - k) = k by omega]
      at this
    rw [← this]; congr 1; omega
  · apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.mp hk
    rw [← h.old _ (by omega)]
    simp only [Function.comp]; congr 1; omega

theorem Walk.next {cas : Server} {root : Digest} {q₀ q : Array Digest} {n i : Nat} (h : Walk cas root q₀ n i)
    (hi : i < n) (hc : Cas.can_be_read cas q₀[n - i - 1]! = true) (hv : (directoryAt cas q₀[n - i - 1]!).valid = true)
    (hf : FilesThere cas q₀[n - i - 1]! (directoryAt cas q₀[n - i - 1]!).n_files.toNat)
    (hn : (directoryAt cas q₀[n - i - 1]!).n_directories.toNat ≤ 100000 - n)
    (hq : Stacking q₀ q (directoryAt cas q₀[n - i - 1]!) (n - i - 1)
      (directoryAt cas q₀[n - i - 1]!).n_directories.toNat) :
    Walk cas root q (n + (directoryAt cas q₀[n - i - 1]!).n_directories.toNat) (i + 1) := by
  have hb := h.bound
  refine ⟨hq.size, by omega, by omega, fun o k => ?_⟩
  have e : n + (directoryAt cas q₀[n - i - 1]!).n_directories.toNat - (i + 1) =
    n - i - 1 + (directoryAt cas q₀[n - i - 1]!).n_directories.toNat := by omega
  rw [e, hq.top, h.runs, h.next_is hi]
  constructor
  · rintro ⟨m, rfl, h1⟩
    obtain ⟨m, rfl, h2⟩ := (Run.through hc hv hf).mp h1
    exact ⟨m, by omega, h2⟩
  · rintro ⟨m, rfl, hr⟩
    exact ⟨m + 1, by omega, (Run.through hc hv hf).mpr ⟨m, rfl, hr⟩⟩

theorem directories_fit {n d : UInt32} (hn : n.toNat ≤ 100000) (h : d.toNat ≤ (100000 - n).toNat) :
    d.toNat ≤ 100000 - n.toNat := by
  rwa [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hn)] at h

theorem left_eq {n i : UInt32} (h : i.toNat < n.toNat) : (n - i - 1).toNat = n.toNat - i.toNat - 1 := by
  have h1 : (n - i).toNat = n.toNat - i.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; simp; omega)), h1]
  rfl

theorem back_eq {n j : UInt32} (h : j.toNat < n.toNat) : (n - 1 - j).toNat = n.toNat - 1 - j.toNat := by
  have h1 : (n - 1).toNat = n.toNat - 1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), h1]

theorem inputs_check_limited (cas : Server) (root d : Digest) (c : uint32_t) :
    Limited cas root d (Inputs.check cas root d c) := by
  generalize h : Inputs.check cas root d c = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (100000 - s.2.2.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ s.2.2.1 = d ∧
        Walk cas root s.2.2.2.2.1 s.2.2.2.1.toNat s.2.2.2.2.2.toNat⌝
    | .inr s => ⌜(∀ x, s.1 = some x → Limited cas root d x) ∧
        (s.1 = none → Limited cas root d (INPUTS_COMPLETE, s.2.2.1, s.2.2.2.1))⌝
  case inv3 => exact fun s => ULift.up (2 ^ 32 - s.2.2.2.toNat)
  case inv4 =>
    rename_i directory _ _
    exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ s.2.2.1 = d ∧
        ∀ j : Nat, j < s.2.2.2.toNat → Cas.can_be_read cas directory.files[j]! = true⌝
    | .inr s => ⌜s.2.1 = cas ∧ (∀ x, s.1 = some x → Limited cas root d x) ∧
        (s.1 = none → s.2.2.1 = d ∧ ∀ j : Nat, j < directory.n_files.toNat → Cas.can_be_read cas directory.files[j]! = true)⌝
  case inv5 => exact fun s => ULift.up (2 ^ 32 - s.2.toNat)
  case inv6 =>
    rename_i stack _ _ _ _ left _ _ _ _ _ _ _ directory _ _ _ _ _ _ _ _ _ _
    exact ⇓ r => match r with
      | .inl t => ⌜Stacking stack t.1 directory left.toNat t.2.toNat⌝
      | .inr t => ⌜Stacking stack t.1 directory left.toNat directory.n_directories.toNat⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_INPUT_DIRECTORIES, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, read_ok_iff] at *
  all_goals try grind [UInt32.toNat_lt]
  case vc1 =>
    rename_i hi _ _ hc hw
    obtain ⟨-, -, rfl, rfl, hw⟩ := hw
    rw [left_eq hi] at hc ⊢
    exact hw.ends (o := (INPUTS_MISSING, some _)) hi (.unreadable hc)
  case vc2 =>
    rename_i hi _ _ hc hv hw
    obtain ⟨-, -, rfl, rfl, hw⟩ := hw
    rw [left_eq hi] at hc hv
    exact hw.ends (o := (INPUTS_INVALID, none)) hi (.malformed hc hv)
  case vc3 =>
    rename_i hi _ _ hc hv hw hj _ _ hm hs
    obtain ⟨-, -, rfl, -, hw⟩ := hw
    obtain ⟨-, -, e, -, hf⟩ := hs
    rw [e] at hm
    rw [left_eq hi] at hc hv hm hf hj ⊢
    exact ⟨e, hw.ends (o := (INPUTS_MISSING, some _)) hi (.file _ hc hv hj hf hm)⟩
  case vc10 =>
    rename_i hi _ _ hc hv hw hn hs
    obtain ⟨-, -, rfl, -, hw⟩ := hw
    obtain ⟨e, hf⟩ := hs.2.2 ‹_ = none›
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hw.bound)] at hn
    rw [left_eq hi] at hc hv hn hf
    rw [e]
    exact hw.too_many hi hc hv hf hn
  case vc11 =>
    rename_i hj _ hq
    obtain ⟨rfl, hq⟩ := hq
    have := hq.bound
    rw [back_eq hj, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hq.next hj⟩
  case vc14 =>
    rename_i hj hq
    have := Nat.le_antisymm hj hq.2.most
    rw [this]
    exact hq.2
  case vc15 =>
    rename_i hi _ _ hc hv hw hn hs
    have hb := hw.2.2.2.2.bound
    have := directories_fit hb hn
    refine ⟨hw.2.2.2.2.size, ?_, by omega, fun _ _ => rfl, fun _ h => by omega⟩
    rw [left_eq hi] at this ⊢
    omega
  case vc16 =>
    rename_i hq hi _ _ hc hv hw hn hs
    obtain ⟨rfl, -, rfl, -, hw⟩ := hw
    obtain ⟨e, hf⟩ := hs.2.2 ‹_ = none›
    have hn := directories_fit hw.bound hn
    have := hw.bound
    rw [left_eq hi] at hc hv hn hf hq
    rw [left_eq hi, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hs.1, e, hw.next hi hc hv hf hn hq⟩
  case vc19 =>
    rename_i hi hw
    obtain ⟨-, -, -, rfl, hw⟩ := hw
    exact hw.done hi
  case vc20 => exact Walk.start cas root _ (by simp only [CHeapArray.zeros, Array.size_replicate])

theorem Run.missing {cas : Server} {ds : List Digest} {o : Outcome} {n : Nat} (h : Run cas ds o n) :
    if o.1 = INPUTS_MISSING then ∃ d, o.2 = some d ∧ Cas.can_be_read cas d = false else o.2 = none := by
  have n1 : INPUTS_COMPLETE ≠ INPUTS_MISSING := by decide
  have n2 : INPUTS_INVALID ≠ INPUTS_MISSING := by decide
  induction h <;> simp_all

/-- The walk depends on what can be read alone. -/
theorem Run.congr {Other : Type} [cas_server Other] {cas : Server} {other : Other}
    (h : ∀ d, Cas.read_whole cas d default = Cas.read_whole other d default) {ds : List Digest} {o : Outcome} {n : Nat}
    (hr : Run cas ds o n) : Run other ds o n := by
  have h1 (d : Digest) : Cas.can_be_read cas d = Cas.can_be_read other d := by simp only [Cas.can_be_read, h]
  have h2 (d : Digest) : directoryAt cas d = directoryAt other d := by simp only [directoryAt, h]
  have h3 (d : Digest) : childrenAt cas d = childrenAt other d := by simp only [childrenAt, h2]
  have h4 (d : Digest) (k : Nat) : FilesThere cas d k ↔ FilesThere other d k := by simp only [FilesThere, h1, h2]
  induction hr with
  | done => exact .done
  | unreadable a => exact .unreadable (h1 _ ▸ a)
  | malformed a b => exact .malformed (h1 _ ▸ a) (h2 _ ▸ b)
  | file j a b c d e =>
    rw [h2]; exact .file j (h1 _ ▸ a) (h2 _ ▸ b) (h2 _ ▸ c) ((h4 _ _).mp d) (by rw [← h1, ← h2]; exact e)
  | step a b c _ ih => exact .step (h1 _ ▸ a) (h2 _ ▸ b) (by rw [← h2]; exact (h4 _ _).mp c) (by rw [← h3]; exact ih)

theorem inputs_check_congr {Other : Type} [cas_server Other] {cas : Server} {other : Other}
    (h : ∀ d, Cas.read_whole cas d default = Cas.read_whole other d default) (root before : Digest) (c : uint32_t) :
    (Inputs.check cas root before c).1 = (Inputs.check other root before c).1 := by
  rcases inputs_check_limited cas root before c with ⟨o, r1, r2, r3, -⟩ | ⟨r1, r2⟩ <;>
    rcases inputs_check_limited other root before c with ⟨o', q1, q2, q3, -⟩ | ⟨q1, q2⟩
  · rw [r3, q3, (Run.unique (r1.congr h) q1).1]
  · exact absurd (q2 _ _ (r1.congr h)) (by omega)
  · exact absurd (r2 _ _ (q1.congr fun d => (h d).symm)) (by omega)
  · rw [r1, q1]

end

theorem inputs_check_missing (cas : blob_map) (root d : Digest) (c : uint32_t) :
    (Inputs.check cas root d c).1 = INPUTS_MISSING → Cas.has cas (Inputs.check cas root d c).2.1 = false := by
  intro h
  rcases inputs_check_limited cas root d c with ⟨o, hr, -, e1, e2⟩ | ⟨e, -⟩
  · have := hr.missing
    simp only [can_be_read_has] at this
    rw [ite_eq_left (e1 ▸ h)] at this
    obtain ⟨m, hm, hc⟩ := this
    rw [e2, hm]
    exact hc
  · rw [e] at h; exact absurd (show INPUTS_INVALID = INPUTS_MISSING from h) (by decide)

theorem execute_missing_eq (d : Digest) : Execution.refused_for_blob d =
    { (default : ExecuteResponse) with status := RPC_FAILED_PRECONDITION, has_missing := true, missing := d } := rfl

theorem execute_refused_eq (c : rpc_code) :
    Execution.refused c = { (default : ExecuteResponse) with status := c } := rfl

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
  ActionCache.GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) default

/-- `Execution.start`, without what a C function needs. -/
theorem execute_start_eq (ac : action_map) (cas : blob_map) (q : ExecuteRequest) :
    Execution.start ac cas q false =
      let a := requested cas q
      let inputs := Inputs.check cas a.input_root_digest default 0
      if Cas.has cas q.action_digest = false then (Execution.refused_for_blob q.action_digest, false)
      else if a.valid = false ∨ ¬Timely a then (Execution.refused RPC_INVALID_ARGUMENT, false)
      else if q.skip_cache_lookup = false ∧ a.do_not_cache = false ∧ (cachedFor ac cas q).1 = RPC_OK then
        ({ (default : ExecuteResponse) with cached_result := true, result := (cachedFor ac cas q).2 }, false)
      else if Cas.has cas a.command_digest = false then (Execution.refused_for_blob a.command_digest, false)
      else if (commanded cas q).valid = false then (Execution.refused RPC_INVALID_ARGUMENT, false)
      else if inputs.1 = INPUTS_MISSING then (Execution.refused_for_blob inputs.2.1, false)
      else if inputs.1 = INPUTS_COMPLETE then (Execution.refused RPC_OK, true)
      else (Execution.refused RPC_INVALID_ARGUMENT, false) := by
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  have hd (d : Digest) := read_whole_ok_iff cas d default
  have hr : (default : ExecuteResponse).result = default := rfl
  have he : ((default : ExecuteResponse).modify_cached_result fun _ => true).result = default := rfl
  simp only [Execution.start, requested, commanded, Timely, cachedFor]
  repeat' split
  all_goals simp_all
  case isFalse.isFalse.isFalse.isTrue.isTrue.isFalse => rfl
  rename_i h _
  intro a b
  rcases h.2 with h | h
  · exact absurd h (Int64.not_lt.mpr a)
  · exact absurd h (Int64.not_lt.mpr b)

theorem execute_started (ac : action_map) (cas : blob_map) (q : ExecuteRequest) :
    Started ac cas q (Execution.start ac cas q false) := by
  have hm := inputs_check_missing cas (requested cas q).input_root_digest default 0
  have h1 : (default : ExecuteResponse).cached_result = false := rfl
  have h2 : (default : ExecuteResponse).has_missing = false := rfl
  have h3 : (default : ExecuteResponse).status = RPC_OK := rfl
  have n1 : RPC_OK ≠ RPC_FAILED_PRECONDITION := by decide
  have n2 : RPC_INVALID_ARGUMENT ≠ RPC_FAILED_PRECONDITION := by decide
  have n3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
  have n4 : INPUTS_COMPLETE ≠ INPUTS_MISSING := by decide
  have hc : ActionCache.GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest)
    default = cachedFor ac cas q := rfl
  have ht : ((requested cas q).has_timeout = true → 0 ≤ (requested cas q).timeout_seconds ∧
    (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS) ↔ Timely (requested cas q) := Iff.rfl
  have hl : Timely (requested cas q) → (requested cas q).has_timeout = true →
    (requested cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS := fun h t => (h t).2
  rw [execute_start_eq]
  simp only [execute_missing_eq, execute_refused_eq]
  obtain ⟨a, ha⟩ : ∃ a, requested cas q = a := ⟨_, rfl⟩
  obtain ⟨c, hd⟩ : ∃ c, commanded cas q = c := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, cachedFor ac cas q = x := ⟨_, rfl⟩
  obtain ⟨inputs, hi⟩ : ∃ i, Inputs.check cas a.input_root_digest default 0 = i := ⟨_, rfl⟩
  simp only [ha, hd, hx, hi] at hm hc ht hl ⊢
  have he : x.1 = RPC_OK → ∃ y, (ActionCache.GetActionResult ac cas
      ((default : GetActionResultRequest).modify_action_digest fun _ => q.action_digest) y).1 = RPC_OK :=
    fun h => ⟨default, hc ▸ h⟩
  repeat' split
  all_goals constructor
  all_goals simp only [ha, hd, hc, hi, ht]
  all_goals clear ha hd hx hi hc ht
  all_goals try grind
