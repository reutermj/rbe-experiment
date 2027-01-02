module

public import spec.claims.Listening
import all spec.claims.Listening
import all impl.Nodes
import all impl.Setup
import all impl.Shards
import all spec.claims.Platform
import all impl.Platform
import all spec.claims.Affinity
import all spec.claims.Platform.Layout
import impl.proofs.Platform
public import impl.proofs.spec.claims.Addresses
import all spec.model.service.Capabilities

/-! Proves the properties of `spec.claims.Listening`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Setup Listening

public section

namespace Setup

/-- An address that is taken was read from the text, and is of this machine where that is asked. -/
theorem addressOf_ok {name value : String} {thisMachine : Bool} {place : UInt32 × UInt16}
    (h : addressOf name value thisMachine = .ok place) :
    Shards.readAddress value = some place ∧ (thisMachine = true → (place.1 >>> 24 == 127) = true) := by
  simp only [addressOf] at h
  cases hr : Shards.readAddress value with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some read =>
    obtain ⟨address, port⟩ := read
    by_cases hm : (thisMachine && address >>> 24 != 127) = true
    · simp [hr, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hr, hm, bind, Except.bind, pure, Except.pure] at h
      have e : place = (address, port) := by simpa using h.symm
      subst e
      refine ⟨rfl, fun ht => ?_⟩
      simpa [ht] using hm

/-- Each address of a list that is taken is of this machine. -/
theorem addresses_ok {name : String} : ∀ {values : List String} {places : List (UInt32 × UInt16)},
    values.mapM (addressOf name · true) = .ok places → ∀ place ∈ places, (place.1 >>> 24 == 127) = true
  | [], places, h => by
    have e : places = [] := by simpa [List.mapM_nil, pure, Except.pure] using h.symm
    simp [e]
  | value :: rest, places, h => by
    rw [List.mapM_cons] at h
    cases ha : addressOf name value true with
    | error e => simp [ha, bind, Except.bind] at h
    | ok place =>
      cases hl : rest.mapM (addressOf name · true) with
      | error e => simp [ha, hl, bind, Except.bind] at h
      | ok others =>
        have e : places = place :: others := by simpa [ha, hl, bind, Except.bind, pure, Except.pure] using h.symm
        intro p hp
        rw [e] at hp
        cases hp with
        | head => exact (addressOf_ok ha).2 rfl
        | tail _ hp => exact addresses_ok hl p hp

/-- What is made of a value that may not be there, if that does not fail. -/
theorem mapM_ok {α β : Type} {g : α → Except String β} {o : Option α} {r : Option β} (h : o.mapM g = .ok r) :
    (o = none ∧ r = none) ∨ ∃ a b, o = some a ∧ g a = .ok b ∧ r = some b := by
  cases o with
  | none => left; simpa [Option.mapM, pure, Except.pure] using h.symm
  | some a =>
    right
    cases hg : g a with
    | error e => simp [Option.mapM, hg, Functor.map, Except.map] at h
    | ok b => exact ⟨a, b, rfl, hg, by simpa [Option.mapM, hg, bind, Except.bind, Functor.map, Except.map] using h.symm⟩

/-- Exactly when an address is taken. -/
theorem addressOf_iff {name value : String} {thisMachine : Bool} {place : UInt32 × UInt16} :
    addressOf name value thisMachine = .ok place ↔
      Shards.readAddress value = some place ∧ (thisMachine = true → (place.1 >>> 24 == 127) = true) := by
  refine ⟨addressOf_ok, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨address, port⟩ := place
  by_cases hm : thisMachine = true
  · have := h2 hm
    simp_all [addressOf, pure, Except.pure]
  · simp_all [addressOf, pure, Except.pure]

/-- Whether an address is taken. -/
theorem addressOf_toBool (name value : String) (thisMachine : Bool) :
    (addressOf name value thisMachine).toBool =
      (Shards.readAddress value).any fun place : UInt32 × UInt16 => !thisMachine || place.1 >>> 24 == 127 := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    cases ha : addressOf name value thisMachine with
    | error e => simp [ha, Except.toBool] at h
    | ok place =>
      obtain ⟨h1, h2⟩ := addressOf_iff.mp ha
      rw [h1]
      cases thisMachine
      · simp
      · simpa using h2 rfl
  · intro h
    cases hr : Shards.readAddress value with
    | none => simp [hr] at h
    | some place =>
      rw [hr] at h
      have : addressOf name value thisMachine = .ok place := addressOf_iff.mpr ⟨hr, fun ht => by subst ht; simpa using h⟩
      simp [this, Except.toBool]

/-- Exactly when a list of addresses is taken. -/
theorem addresses_iff {name : String} : ∀ {values : List String} {places : List (UInt32 × UInt16)},
    values.mapM (addressOf name · true) = .ok places ↔
      values.mapM Shards.readAddress = some places ∧ ∀ place ∈ places, (place.1 >>> 24 == 127) = true
  | [], places => by
    rw [List.mapM_nil, List.mapM_nil]
    change Except.ok [] = Except.ok places ↔ some [] = some places ∧ _
    constructor
    · intro h; cases h; exact ⟨rfl, fun _ hp => by cases hp⟩
    · rintro ⟨h, -⟩; cases h; rfl
  | value :: rest, places => by
    rw [List.mapM_cons, List.mapM_cons]
    cases ha : addressOf name value true with
    | error e =>
      have hn : ∀ place, ¬(Shards.readAddress value = some place ∧ (place.1 >>> 24 == 127) = true) := fun place h => by
        have := (addressOf_iff (name := name) (thisMachine := true)).mpr ⟨h.1, fun _ => h.2⟩
        rw [ha] at this; cases this
      cases hr : Shards.readAddress value with
      | none => simp [bind, Except.bind]
      | some place =>
        have hp := hn place
        simp only [hr, true_and] at hp
        cases hl : rest.mapM Shards.readAddress with
        | none => simp [bind, Except.bind]
        | some others =>
          simp only [bind, Except.bind, Option.bind, pure, Option.some.injEq]
          constructor
          · intro h; cases h
          · rintro ⟨rfl, h⟩
            exact absurd (h place (by simp)) hp
    | ok place =>
      obtain ⟨hr, hh⟩ := addressOf_iff.mp ha
      have ih := fun places => addresses_iff (name := name) (values := rest) (places := places)
      cases hl : rest.mapM (addressOf name · true) with
      | error e =>
        cases hl' : rest.mapM Shards.readAddress with
        | none => simp [bind, Except.bind, hr]
        | some others =>
          have hno : ¬∀ p ∈ others, (p.1 >>> 24 == 127) = true := fun h => by
            have := (ih others).mpr ⟨hl', h⟩
            rw [hl] at this; cases this
          simp only [bind, Except.bind, Option.bind, pure, hr, Option.some.injEq]
          constructor
          · intro h; cases h
          · rintro ⟨rfl, h⟩
            exact absurd (fun p hp => h p (List.mem_cons_of_mem _ hp)) hno
      | ok others =>
        obtain ⟨hl', hall⟩ := (ih others).mp hl
        simp only [bind, Except.bind, Option.bind, pure, Except.pure, hr, hl', Except.ok.injEq, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hh rfl
            · exact hall p hp⟩
        · rintro ⟨rfl, -⟩; rfl

/-- Just which memory is taken: the usual without the flag, and else the GiB that it says if those are enough. -/
theorem memoryOf_iff {f : program_flags} {bytes : Nat} :
    memoryOf f = .ok bytes ↔ match f.lookup "--memory" with
      | none => bytes = defaultMemory * 1073741824
      | some text => ∃ gib, Platform.number text = some gib ∧ minMemory ≤ gib ∧ bytes = gib * 1073741824 := by
  simp only [memoryOf, number]
  cases f.lookup "--memory" with
  | none =>
    change Except.ok (defaultMemory * 1073741824) = Except.ok bytes ↔ bytes = defaultMemory * 1073741824
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]
  | some text =>
    cases ht : Platform.number text with
    | none => simp [ht, Option.filter, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some gib =>
      by_cases hg : minMemory ≤ gib
      · simp only [ht, Option.filter, hg, decide_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq]
        constructor
        · intro h; exact ⟨gib, rfl, hg, h.symm⟩
        · rintro ⟨g, rfl, -, h⟩; exact h.symm
      · simp only [ht, Option.filter, hg, decide_false, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Option.some.injEq]
        constructor
        · intro h; cases h
        · rintro ⟨g, rfl, h, -⟩; exact absurd h hg

theorem largest_blob : MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat = 1073741824 := by decide

theorem memoryOf_none {f : program_flags} (hl : f.lookup "--memory" = none) : memoryOf f = .ok (defaultMemory * 1073741824) := by
  have := @memoryOf_iff f (defaultMemory * 1073741824)
  rw [hl] at this
  exact this.mpr rfl

theorem memoryOf_some {f : program_flags} {text : String} (hl : f.lookup "--memory" = some text) {bytes : Nat} :
    memoryOf f = .ok bytes ↔ ∃ gib, Platform.number text = some gib ∧ minMemory ≤ gib ∧ bytes = gib * 1073741824 := by
  have := @memoryOf_iff f bytes
  rw [hl] at this
  exact this

/-- Enough GiB are those that are more than the largest blob. -/
theorem enough (gib : Nat) : minMemory ≤ gib ↔ gib * 1073741824 > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat := by
  simp only [minMemory, largest_blob]; omega

theorem toBool_ok {α : Type} {x : Except String α} {a : α} (h : x = .ok a) : x.toBool = true := by rw [h]; rfl
theorem toBool_error {α : Type} {x : Except String α} {e : String} (h : x = .error e) : x.toBool = false := by rw [h]; rfl

/-- Whether the memory is taken, in the words of the properties. -/
theorem memoryOf_toBool (f : program_flags) : (memoryOf f).toBool = has_good_memory f := by
  cases hl : f.lookup "--memory" with
  | none =>
    rw [toBool_ok (memoryOf_none hl)]
    simp only [has_good_memory, MEMORY, hl]
  | some text =>
    have hs := fun bytes => memoryOf_some hl (bytes := bytes)
    cases ht : Platform.number text with
    | none =>
      cases hb : memoryOf f with
      | error e =>
        rw [← hb, toBool_error hb]
        simp only [has_good_memory, MEMORY, hl, Platform.number_of, ht, Option.any_none]
      | ok bytes => obtain ⟨gib, h, -⟩ := (hs bytes).mp hb; rw [ht] at h; cases h
    | some gib =>
      have hgood : has_good_memory f = decide (gib * 1073741824 > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat) := by
        unfold has_good_memory
        rw [show f.lookup MEMORY = some text from hl]
        show (Platform.number text).any _ = _
        rw [ht, Option.any_some]
      rw [hgood]
      by_cases hg : minMemory ≤ gib
      · rw [toBool_ok ((hs _).mpr ⟨gib, ht, hg, rfl⟩)]
        exact (decide_eq_true ((enough gib).mp hg)).symm
      · cases hb : memoryOf f with
        | error e =>
          rw [← hb, toBool_error hb]
          exact (decide_eq_false fun h => hg ((enough gib).mpr h)).symm
        | ok bytes =>
          obtain ⟨g, h, hm, -⟩ := (hs bytes).mp hb
          rw [ht] at h; cases h
          exact absurd hm hg

/-- The memory that is taken fits the largest blob, and is what the flag says. -/
theorem memoryOf_fits {f : program_flags} {bytes : Nat} (h : memoryOf f = .ok bytes) :
    fits_largest_blob (some bytes) = true ∧ is_memory_told f (some bytes) = true := by
  cases hl : f.lookup "--memory" with
  | none =>
    rw [memoryOf_none hl] at h
    cases h
    refine ⟨?_, by simp only [is_memory_told, MEMORY, hl, Option.all_some]⟩
    have hd : defaultMemory * 1073741824 ≥ 1073741824 := by simp only [defaultMemory]; omega
    rw [fits_largest_blob, Option.all_some, largest_blob]
    exact decide_eq_true hd
  | some text =>
    obtain ⟨gib, ht, hg, rfl⟩ := (memoryOf_some hl).mp h
    have hm := (enough gib).mp hg
    have e1 : gib * 1073741824 / 1073741824 = gib := by omega
    have e2 : gib * 1073741824 % 1073741824 = 0 := by omega
    constructor
    · rw [fits_largest_blob, Option.all_some]
      exact decide_eq_true (by omega)
    · simp only [is_memory_told, MEMORY, hl, Option.all_some, e1, e2, Platform.number_of, ht, decide_true, Bool.and_self]

theorem ok_of_toBool {α : Type} {x : Except String α} (h : x.toBool = true) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h

/-- Exactly when a place is taken, and what it is then. -/
theorem placeOf_iff {name said : String} {thisMachine : Bool} {place : Place} :
    placeOf name said thisMachine = .ok place ↔ place.said = said ∧ addressOf name said thisMachine = .ok (place.address, place.port) := by
  obtain ⟨said', address, port⟩ := place
  simp only [placeOf, bind, Except.bind, pure, Except.pure]
  cases addressOf name said thisMachine with
  | error e => simp
  | ok v =>
    obtain ⟨a, p⟩ := v
    simp only [Except.ok.injEq, Place.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem placeOf_toBool (name said : String) (thisMachine : Bool) :
    (placeOf name said thisMachine).toBool = (addressOf name said thisMachine).toBool := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨place, hp⟩ := ok_of_toBool h
    exact toBool_ok (placeOf_iff.mp hp).2
  · intro h
    obtain ⟨v, hv⟩ := ok_of_toBool h
    exact toBool_ok (placeOf_iff (place := { said, address := v.1, port := v.2 })|>.mpr ⟨rfl, hv⟩)

/-- Reading each of some characters as text is reading the characters. -/
theorem mapM_ofList : ∀ l : List (List Char), (l.map String.ofList).mapM Shards.readAddress = l.mapM Shards.addressIn
  | [] => rfl
  | t :: rest => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_ofList rest]
    simp [Shards.readAddress]

/-- Exactly when shards are taken, and what they are then. -/
theorem shardsOf_iff {names : String} {shards : String × List (UInt32 × UInt16)} :
    shardsOf names = .ok shards ↔ shards.1 = names ∧ Shards.readNames names = some shards.2
      ∧ ∀ place ∈ shards.2, (place.1 >>> 24 == 127) = true := by
  obtain ⟨said, places⟩ := shards
  simp only [shardsOf, bind, Except.bind, pure, Except.pure, Shards.readNames, ← mapM_ofList]
  cases hl : List.mapM (fun x => addressOf "--shards" x true) ((Shards.parts ',' names.toList).map String.ofList) with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨-, h1, h2⟩
    have := (addresses_iff (name := "--shards")).mpr ⟨h1, h2⟩
    rw [hl] at this; cases this
  | ok v =>
    obtain ⟨h1, h2⟩ := addresses_iff.mp hl
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h, -⟩; rw [h1] at h; cases h; exact ⟨rfl, rfl⟩

/-- What is made of a value that may not be there is taken exactly if the value is not there, or what is made of it is taken. -/
theorem mapM_toBool {α β : Type} (g : α → Except String β) (o : Option α) : (o.mapM g).toBool = o.all fun a => (g a).toBool := by
  cases o with
  | none => rfl
  | some a => cases hg : g a <;> simp [Option.mapM, hg, Except.toBool, Functor.map, Except.map]

/-- Just which time is taken: the usual without the flag, and else the seconds that it says if those are no more than a day. -/
theorem graceOf_iff {f : program_flags} {ms : Nat} : graceOf f = .ok ms ↔ match f.lookup "--grace" with
    | none => ms = 900000
    | some text => ∃ seconds, Platform.number text = some seconds ∧ seconds ≤ maxGrace ∧ ms = seconds * 1000 := by
  simp only [graceOf, number]
  cases f.lookup "--grace" with
  | none =>
    change Except.ok 900000 = Except.ok ms ↔ ms = 900000
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]
  | some text =>
    cases ht : Platform.number text with
    | none => simp [ht, Option.filter, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some seconds =>
      by_cases hg : seconds ≤ maxGrace
      · simp only [ht, Option.filter, Nat.zero_le, decide_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Nat.not_lt.mpr hg,
          gt_iff_lt, Except.ok.injEq, Option.some.injEq]
        constructor
        · intro h; exact ⟨seconds, rfl, hg, h.symm⟩
        · rintro ⟨g, rfl, -, h⟩; exact h.symm
      · simp only [ht, Option.filter, Nat.zero_le, decide_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Nat.not_le.mp hg,
          gt_iff_lt, throw, throwThe, MonadExceptOf.throw, Option.some.injEq]
        constructor
        · intro h; cases h
        · rintro ⟨g, rfl, h, -⟩; exact absurd h hg

theorem graceOf_toBool (f : program_flags) : (graceOf f).toBool = has_good_grace f := by
  have hs := fun ms => graceOf_iff (f := f) (ms := ms)
  rw [Bool.eq_iff_iff]
  cases hl : f.lookup "--grace" with
  | none =>
    simp only [hl] at hs
    simp [toBool_ok ((hs _).mpr rfl), has_good_grace, GRACE, hl]
  | some text =>
    simp only [hl] at hs
    have e : has_good_grace f = true ↔ ∃ seconds, Platform.number text = some seconds ∧ seconds ≤ maxGrace := by
      simp only [has_good_grace, GRACE, hl, Option.all_some, Platform.number_of, Option.any_eq_true, decide_eq_true_eq]
      rfl
    rw [e]
    constructor
    · intro h
      obtain ⟨ms, h⟩ := ok_of_toBool h
      obtain ⟨seconds, h1, h2, -⟩ := (hs ms).mp h
      exact ⟨seconds, h1, h2⟩
    · rintro ⟨seconds, h1, h2⟩
      exact toBool_ok ((hs _).mpr ⟨seconds, h1, h2, rfl⟩)

/-- Whether the flags of a server make sense together. -/
def sense (f : program_flags) : Bool :=
  !((f.lookup "--execute").isSome && (f.lookup "--workers").isSome) && !(f.lookup "--execute" == some "")
    && !((f.lookup "--execute").isNone && ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any
      (fun name => (f.lookup name).isSome))
    && !((f.lookup "--grace").isSome && (f.lookup "--execute").isNone && (f.lookup "--workers").isNone)

/-- Exactly when a server is taken, and what it is then. -/
theorem server_iff {f : program_flags} {s : Server} : server f = .ok s ↔ sense f = true
    ∧ placeOf "--listen" ((f.lookup "--listen").getD defaultListen) ((f.lookup "--execute").isSome || (f.lookup "--workers").isSome)
      = .ok s.clients
    ∧ (f.lookup "--workers").mapM (placeOf "--workers" · true) = .ok s.workers ∧ memoryOf f = .ok s.memory
    ∧ (f.lookup "--shards").mapM shardsOf = .ok s.shards ∧ s.execute = f.lookup "--execute"
    ∧ s.inProgress = inProgressOf s.memory s.shards.isSome ∧ graceOf f = .ok s.grace := by
  obtain ⟨execute, workers, clients, shards, memory, inProgress, grace⟩ := s
  simp only [server, sense, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  split
  · next c =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp only [c, Bool.not_true, Bool.false_and, Bool.false_eq_true, false_and] at h
  split
  · next c =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp only [c, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and] at h
  split
  · next c =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp only [c, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and] at h
  split
  · next c =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp only [c, Bool.not_true, Bool.and_false, Bool.false_eq_true, false_and] at h
  next c1 c2 c3 c4 =>
  have hs : (!((f.lookup "--execute").isSome && (f.lookup "--workers").isSome) && !(f.lookup "--execute" == some "")
      && !((f.lookup "--execute").isNone && ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any
        (fun name => (f.lookup name).isSome))
      && !((f.lookup "--grace").isSome && (f.lookup "--execute").isNone && (f.lookup "--workers").isNone)) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨Bool.eq_false_iff.mpr c1, Bool.eq_false_iff.mpr c2⟩, Bool.eq_false_iff.mpr c3⟩, Bool.eq_false_iff.mpr (by simpa using c4)⟩
  rw [hs]
  cases placeOf "--listen" ((f.lookup "--listen").getD defaultListen) ((f.lookup "--execute").isSome || (f.lookup "--workers").isSome) with
  | error e => simp
  | ok a =>
    cases (f.lookup "--workers").mapM (placeOf "--workers" · true) with
    | error e => simp
    | ok b =>
      cases memoryOf f with
      | error e => simp
      | ok c =>
        cases (f.lookup "--shards").mapM shardsOf with
        | error e => simp
        | ok d =>
          cases graceOf f with
          | error e => simp
          | ok g =>
            simp only [Except.ok.injEq, Server.mk.injEq, true_and]
            constructor
            · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What a server that is not refused has of its flags. -/
theorem server_ok {f : program_flags} {s : Server} (h : server f = .ok s) :
    s.execute = f.lookup "--execute" ∧ s.workers.isSome = (f.lookup "--workers").isSome
    ∧ addressOf "--listen" ((f.lookup "--listen").getD defaultListen) ((f.lookup "--execute").isSome || (f.lookup "--workers").isSome)
      = .ok (s.clients.address, s.clients.port)
    ∧ (∀ w, s.workers = some w → ∃ said, f.lookup "--workers" = some said ∧ addressOf "--workers" said true = .ok (w.address, w.port))
    ∧ (∀ shards, s.shards = some shards → ∀ place ∈ shards.2, (place.1 >>> 24 == 127) = true) := by
  obtain ⟨-, h1, h2, -, h4, h5, -⟩ := server_iff.mp h
  refine ⟨h5, ?_, (placeOf_iff.mp h1).2, ?_, ?_⟩
  · rcases mapM_ok h2 with ⟨e1, e2⟩ | ⟨a, b, e1, _, e2⟩ <;> simp [e1, e2]
  · intro w hw
    rcases mapM_ok h2 with ⟨_, e2⟩ | ⟨said, b, e1, e3, e2⟩
    · simp [e2] at hw
    · rw [e2] at hw; cases hw
      exact ⟨said, e1, (placeOf_iff.mp e3).2⟩
  · intro found hf place hp
    rcases mapM_ok h4 with ⟨_, e2⟩ | ⟨names, b, _, e3, e2⟩
    · simp [e2] at hf
    · rw [e2] at hf; cases hf
      exact (shardsOf_iff.mp e3).2.2 place hp

/-- Exactly when a shard is taken, and what it is then. -/
theorem shard_iff {f : program_flags} {s : Shard} : shard f = .ok s ↔
    ∃ said, f.lookup "--listen" = some said ∧ placeOf "--listen" said true = .ok s.listen ∧ memoryOf f = .ok s.memory := by
  obtain ⟨listen, memory⟩ := s
  simp only [shard, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases f.lookup "--listen" with
  | none => simp
  | some said =>
    simp only [Option.some.injEq, exists_eq_left']
    cases placeOf "--listen" said true with
    | error e => simp
    | ok a =>
      cases memoryOf f with
      | error e => simp
      | ok b =>
        simp only [Except.ok.injEq, Shard.mk.injEq]

theorem shard_ok {f : program_flags} {s : Shard} (h : shard f = .ok s) :
    ∃ said, f.lookup "--listen" = some said ∧ addressOf "--listen" said true = .ok (s.listen.address, s.listen.port) := by
  obtain ⟨said, h1, h2, -⟩ := shard_iff.mp h
  exact ⟨said, h1, (placeOf_iff.mp h2).2⟩

/-- Exactly when a worker is taken, and what it is then. -/
theorem worker_iff {f : program_flags} {s : Worker} : worker f = .ok s ↔
    ∃ said, f.lookup "--server" = some said ∧ f.lookup "--directory" = some s.directory ∧ s.directory ≠ ""
      ∧ addressOf "--server" said true = .ok (s.address, s.port) ∧ memoryOf f = .ok s.memory := by
  obtain ⟨address, port, directory, memory⟩ := s
  simp only [worker, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases f.lookup "--server" with
  | none => simp
  | some said =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hd : f.lookup "--directory" with
    | none => simp [Option.filter]
    | some d =>
      by_cases he : d = ""
      · subst he
        have hem : ("" : String).isEmpty = true := by simp
        simp only [Option.filter, hem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
          Option.some.injEq]
        rintro ⟨rfl, h, -⟩
        exact h rfl
      · have hn : d.isEmpty = false := by simpa using he
        simp only [Option.filter, hn, Bool.not_false, ↓reduceIte, Option.some.injEq]
        cases addressOf "--server" said true with
        | error e => simp
        | ok v =>
          obtain ⟨a, p⟩ := v
          cases memoryOf f with
          | error e => simp
          | ok b =>
            simp only [Except.ok.injEq, Worker.mk.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, he, ⟨rfl, rfl⟩, rfl⟩
            · rintro ⟨rfl, -, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

theorem worker_ok {f : program_flags} {s : Worker} (h : worker f = .ok s) :
    ∃ said, f.lookup "--server" = some said ∧ addressOf "--server" said true = .ok (s.address, s.port) := by
  obtain ⟨said, h1, -, -, h2, -⟩ := worker_iff.mp h
  exact ⟨said, h1, h2⟩

/-- Whether each part of a server's flags is taken, in the words of the properties. -/
theorem listen_toBool (f : program_flags) (here : Bool) :
    (placeOf "--listen" ((f.lookup "--listen").getD defaultListen) here).toBool = has_good_place_to_listen f here := by
  rw [placeOf_toBool, addressOf_toBool]
  simp [has_good_place_to_listen, LISTEN, USUAL_LISTEN, defaultListen, are_of_this_machine]

theorem here_toBool (f : program_flags) (name flag : String) :
    ((f.lookup flag).mapM (placeOf name · true)).toBool = (!has_flag f flag || names_address_here f flag) := by
  rw [mapM_toBool]
  cases hl : f.lookup flag with
  | none => simp [has_flag, hl]
  | some said => simp [has_flag, hl, names_address_here, placeOf_toBool, addressOf_toBool, are_of_this_machine]

theorem shardsOf_toBool (names : String) :
    (shardsOf names).toBool = (Shards.readNames names).any fun places => are_of_this_machine (places.map (·.1)) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨shards, hs⟩ := ok_of_toBool h
    obtain ⟨-, h1, h2⟩ := shardsOf_iff.mp hs
    rw [h1]
    simpa [are_of_this_machine] using fun a b hp => by simpa using h2 (a, b) hp
  · intro h
    cases hr : Shards.readNames names with
    | none => simp [hr] at h
    | some places =>
      rw [hr] at h
      have hall : ∀ place ∈ places, (place.1 >>> 24 == 127) = true := by
        simpa [are_of_this_machine] using h
      exact toBool_ok (shardsOf_iff (shards := (names, places))|>.mpr ⟨rfl, hr, hall⟩)

theorem shards_toBool (f : program_flags) :
    ((f.lookup "--shards").mapM shardsOf).toBool = (!has_flag f SHARDS || names_addresses_here f SHARDS) := by
  rw [mapM_toBool]
  cases hl : f.lookup "--shards" with
  | none => simp [has_flag, SHARDS, hl]
  | some names => simp [has_flag, SHARDS, hl, names_addresses_here, shardsOf_toBool]

/-- Whether a server is taken. -/
theorem server_toBool (f : program_flags) : (server f).toBool = (sense f
    && (placeOf "--listen" ((f.lookup "--listen").getD defaultListen)
      ((f.lookup "--execute").isSome || (f.lookup "--workers").isSome)).toBool
    && ((f.lookup "--workers").mapM (placeOf "--workers" · true)).toBool && (memoryOf f).toBool
    && ((f.lookup "--shards").mapM shardsOf).toBool && (graceOf f).toBool) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := ok_of_toBool h
    obtain ⟨h0, h1, h2, h3, h4, -, -, h5⟩ := server_iff.mp hs
    rw [h0, toBool_ok h1, toBool_ok h2, toBool_ok h3, toBool_ok h4, toBool_ok h5]
    rfl
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨grace, h5⟩ := ok_of_toBool h5
    obtain ⟨clients, h1⟩ := ok_of_toBool h1
    obtain ⟨workers, h2⟩ := ok_of_toBool h2
    obtain ⟨memory, h3⟩ := ok_of_toBool h3
    obtain ⟨shards, h4⟩ := ok_of_toBool h4
    let s : Server :=
      { execute := f.lookup "--execute", workers, clients, shards, memory, inProgress := inProgressOf memory shards.isSome, grace }
    exact toBool_ok (server_iff (s := s) |>.mpr ⟨h0, h1, h2, h3, h4, rfl, rfl, h5⟩)

/-- Whether a flag is an address of this machine, by whether that is taken. -/
theorem here_iff (f : program_flags) (name flag : String) :
    names_address_here f flag = true ↔ ∃ said place, f.lookup flag = some said ∧ addressOf name said true = .ok place := by
  cases hl : f.lookup flag with
  | none => simp [names_address_here, hl]
  | some said =>
    have := addressOf_toBool name said true
    simp only [names_address_here, hl, Option.bind_some, are_of_this_machine]
    constructor
    · intro h
      obtain ⟨place, hp⟩ := ok_of_toBool (x := addressOf name said true) (by rw [this]; simpa using h)
      exact ⟨said, place, rfl, hp⟩
    · rintro ⟨said', place, he, hp⟩
      cases he
      have := this ▸ toBool_ok hp
      simpa using this

/-- Whether a shard is taken. -/
theorem shard_toBool (f : program_flags) : (shard f).toBool = (names_address_here f LISTEN && has_good_memory f) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, ← memoryOf_toBool, here_iff f "--listen"]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := ok_of_toBool h
    obtain ⟨said, h1, h2, h3⟩ := shard_iff.mp hs
    exact ⟨⟨said, _, h1, (placeOf_iff.mp h2).2⟩, toBool_ok h3⟩
  · rintro ⟨⟨said, place, h1, h2⟩, h3⟩
    obtain ⟨memory, h3⟩ := ok_of_toBool h3
    exact toBool_ok (shard_iff (s := { listen := { said, address := place.1, port := place.2 }, memory })|>.mpr
      ⟨said, h1, placeOf_iff.mpr ⟨rfl, h2⟩, h3⟩)

/-- Whether a worker is taken. -/
theorem worker_toBool (f : program_flags) : (worker f).toBool =
    (names_address_here f SERVER && has_flag f DIRECTORY && !has_no_value f DIRECTORY && has_good_memory f) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, ← memoryOf_toBool, here_iff f "--server"]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := ok_of_toBool h
    obtain ⟨said, h1, h2, h3, h4, h5⟩ := worker_iff.mp hs
    refine ⟨⟨⟨⟨said, _, h1, h4⟩, ?_⟩, ?_⟩, toBool_ok h5⟩
    · simp [has_flag, DIRECTORY, h2]
    · simp [has_no_value, DIRECTORY, h2, h3]
  · rintro ⟨⟨⟨⟨said, place, h1, h2⟩, h3⟩, h4⟩, h5⟩
    obtain ⟨memory, h5⟩ := ok_of_toBool h5
    cases hd : f.lookup "--directory" with
    | none => simp [has_flag, DIRECTORY, hd] at h3
    | some directory =>
      have hne : directory ≠ "" := by simpa [has_no_value, DIRECTORY, hd] using h4
      exact toBool_ok (worker_iff (s := { address := place.1, port := place.2, directory, memory })|>.mpr
        ⟨said, h1, hd, hne, h2, h5⟩)

end Setup

/-! ## A server -/

#property prop_a_server_is_taken_if_its_flags_are_good by
  intro f
  have h : refuses_server (server_for f) = !(server f).toBool := rfl
  simp only [prop_a_server_is_taken_if_its_flags_are_good, h, server_toBool, listen_toBool, here_toBool, memoryOf_toBool,
    shards_toBool, graceOf_toBool]
  have e1 : (f.lookup "--execute").isSome = has_flag f EXECUTE := rfl
  have e2 : (f.lookup "--workers").isSome = has_flag f WORKERS := rfl
  have e3 : (f.lookup "--execute" == some "") = has_no_value f EXECUTE := rfl
  have e4 : (["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any fun name => (f.lookup name).isSome)
      = names_machine f := rfl
  have e5 : (f.lookup "--execute").isNone = !has_flag f EXECUTE := by simp [has_flag, EXECUTE]
  have e8 : (f.lookup "--workers").isNone = !has_flag f WORKERS := by simp [has_flag, WORKERS]
  have e9 : (f.lookup "--grace").isSome = has_flag f GRACE := rfl
  simp only [make_sense_for_server, have_good_places_for_server, sense, e1, e2, e3, e4, e5, e8, e9]
  have e6 : has_flag f "--workers" = has_flag f WORKERS := rfl
  have e7 : names_address_here f "--workers" = names_address_here f WORKERS := rfl
  rw [e6, e7]
  have hv : has_flag f EXECUTE = false → has_no_value f EXECUTE = false := by
    cases hl : f.lookup EXECUTE <;> simp [has_flag, has_no_value, hl]
  simp only [CStyle.CCond.isTrue, id]
  revert hv
  generalize has_good_place_to_listen f (has_flag f EXECUTE || has_flag f WORKERS) = c
  generalize has_flag f EXECUTE = a, has_flag f WORKERS = b
  generalize has_no_value f EXECUTE = d, names_machine f = e, has_good_memory f = m,
    names_address_here f WORKERS = w, has_flag f SHARDS = x, names_addresses_here f SHARDS = y, has_flag f GRACE = g, has_good_grace f = t
  cases g <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases m <;> cases w <;> cases x <;> cases y <;> simp

#property prop_a_server_is_as_its_flags_say by
  intro f
  simp only [prop_a_server_is_as_its_flags_say]
  cases hs : server f with
  | error e => simp [server_for, hs, has_directory_told, has_places_told, has_places_as_written, Except.toOption]
  | ok s =>
    obtain ⟨-, h1, h2, -, h4, h5⟩ := server_iff.mp hs
    obtain ⟨c1, c2⟩ := placeOf_iff.mp h1
    have c3 := (addressOf_iff.mp c2).1
    have t1 : has_directory_told f (.ok s) = true := by simp [has_directory_told, Except.toOption, EXECUTE, h5]
    have w : s.workers.map (·.said) = f.lookup WORKERS ∧ s.workers.all is_as_written = true := by
      rcases mapM_ok h2 with ⟨e1, e2⟩ | ⟨said, b, e1, e3, e2⟩
      · simp [e1, e2, WORKERS]
      · obtain ⟨d1, d2⟩ := placeOf_iff.mp e3
        simp [e1, e2, WORKERS, d1, is_as_written, (addressOf_iff.mp d2).1]
    have sh : s.shards.map (·.1) = f.lookup SHARDS ∧ (s.shards.all fun shards => Shards.readNames shards.1 = some shards.2) = true := by
      rcases mapM_ok h4 with ⟨e1, e2⟩ | ⟨names, b, e1, e3, e2⟩
      · simp [e1, e2, SHARDS]
      · obtain ⟨d1, d2, -⟩ := shardsOf_iff.mp e3
        simp [e1, e2, SHARDS, d1, d2]
    have t2 : has_places_told f (.ok s) = true := by
      simp [has_places_told, Except.toOption, c1, w.1, sh.1, LISTEN, USUAL_LISTEN, defaultListen]
    have t3 : has_places_as_written (.ok s) = true := by
      simp [has_places_as_written, Except.toOption, is_as_written, c1, c3, w.2, sh.2]
    simp [server_for, hs, t1, t2, t3, CStyle.CCond.isTrue]

#property prop_a_server_answers_Execute_if_it_runs_actions by
  intro f
  cases hs : server f <;>
    simp [prop_a_server_answers_Execute_if_it_runs_actions, server_for, hs, runs_actions_itself, has_workers, answers_Execute,
      Except.toOption, Server.runsActions]

#property prop_a_server_that_runs_actions_listens_on_this_machine_alone by
  intro f
  simp only [prop_a_server_that_runs_actions_listens_on_this_machine_alone]
  cases hs : server f with
  | error e => simp [server_for, hs, server_listens_at, are_of_this_machine]
  | ok s =>
    obtain ⟨h1, h2, h3, h4, -⟩ := server_ok hs
    have e1 : runs_actions_itself (.ok s) = has_flag f EXECUTE := by simp [runs_actions_itself, Except.toOption, has_flag, EXECUTE, h1]
    have e2 : has_workers (.ok s) = has_flag f WORKERS := by simp [has_workers, Except.toOption, has_flag, WORKERS, h2]
    simp only [server_for, hs, e1, e2]
    cases he : has_flag f EXECUTE <;> cases hf : has_flag f WORKERS
    case false.false => simp [CStyle.CCond.isTrue]
    all_goals
      have ht : ((f.lookup "--execute").isSome || (f.lookup "--workers").isSome) = true := by
        simp only [has_flag, EXECUTE, WORKERS] at he hf
        simp [he, hf]
      have h5 : (s.clients.address >>> 24 == 127) = true := (addressOf_ok h3).2 ht
      have h5 : s.clients.address >>> 24 = 127 := by simpa using h5
      have h6 : ∀ w, s.workers = some w → (w.address >>> 24 == 127) = true := fun w hw => by
        obtain ⟨said, -, ha⟩ := h4 w hw
        exact (addressOf_ok ha).2 rfl
      cases hw : s.workers with
      | none => simpa [CStyle.CCond.isTrue, server_listens_at, are_of_this_machine, hw] using h5
      | some w =>
        simpa [CStyle.CCond.isTrue, server_listens_at, are_of_this_machine, hw] using And.intro h5 (by simpa using h6 w hw)

#property prop_a_server_has_its_shards_on_this_machine by
  intro f
  simp only [prop_a_server_has_its_shards_on_this_machine]
  cases hs : server f with
  | error e => simp [server_for, hs, shards_are_at, are_of_this_machine]
  | ok s =>
    obtain ⟨-, -, -, -, h5⟩ := server_ok hs
    cases hh : s.shards with
    | none => simp [server_for, hs, shards_are_at, are_of_this_machine, hh]
    | some shards =>
      have := h5 shards hh
      simpa [CStyle.CCond.isTrue, server_for, hs, shards_are_at, are_of_this_machine, hh] using fun a b hp => this (a, b) hp

#property prop_a_server_waits_for_workers_as_long_as_told by
  intro f
  simp only [prop_a_server_waits_for_workers_as_long_as_told]
  cases hs : server f with
  | error e =>
    have : is_grace_told f (server_for f) = true := by rw [server_for, hs]; rfl
    simp [this, CStyle.CCond.isTrue]
  | ok s =>
    have h := graceOf_iff.mp (server_iff.mp hs).2.2.2.2.2.2.2
    cases hl : f.lookup "--grace" with
    | none =>
      simp only [hl] at h
      have : is_grace_told f (server_for f) = true := by
        simp only [server_for, hs, is_grace_told, Except.toOption, GRACE, hl, Option.all_some, decide_eq_true_eq]
        rw [h]; rfl
      simp [this, CStyle.CCond.isTrue]
    | some text =>
      simp only [hl] at h
      obtain ⟨seconds, h1, -, h2⟩ := h
      simp [server_for, hs, is_grace_told, Except.toOption, GRACE, hl, h2, Platform.number_of, h1]

/-! ## A shard and a worker -/

#property prop_a_shard_listens_on_this_machine_alone by
  intro f
  simp only [prop_a_shard_listens_on_this_machine_alone]
  cases hs : shard f with
  | error e => simp [shard_for, hs, shard_listens_at, are_of_this_machine, Except.toOption]
  | ok s =>
    obtain ⟨said, -, ha⟩ := shard_ok hs
    simpa [CStyle.CCond.isTrue, shard_for, hs, shard_listens_at, are_of_this_machine, Except.toOption] using (addressOf_ok ha).2 rfl

#property prop_a_worker_has_its_server_on_this_machine by
  intro f
  simp only [prop_a_worker_has_its_server_on_this_machine]
  cases hs : worker f with
  | error e => simp [worker_for, hs, worker_connects_to, are_of_this_machine, Except.toOption]
  | ok s =>
    obtain ⟨said, -, ha⟩ := worker_ok hs
    simpa [CStyle.CCond.isTrue, worker_for, hs, worker_connects_to, are_of_this_machine, Except.toOption] using (addressOf_ok ha).2 rfl

#property prop_a_shard_is_taken_if_its_flags_are_good by
  intro f
  have h : refuses_shard (shard_for f) = !(shard f).toBool := rfl
  simp only [prop_a_shard_is_taken_if_its_flags_are_good, h, shard_toBool]
  generalize names_address_here f LISTEN = a, has_good_memory f = m
  cases a <;> cases m <;> simp

#property prop_a_shard_is_as_its_flags_say by
  intro f
  simp only [prop_a_shard_is_as_its_flags_say]
  cases hs : shard f with
  | error e => simp [shard_for, hs, is_shard_told, Except.toOption]
  | ok s =>
    obtain ⟨said, e1, e2, -⟩ := shard_iff.mp hs
    obtain ⟨d1, d2⟩ := placeOf_iff.mp e2
    simp [shard_for, hs, is_shard_told, Except.toOption, LISTEN, e1, d1, is_as_written, (addressOf_iff.mp d2).1]

#property prop_a_worker_is_taken_if_its_flags_are_good by
  intro f
  have h : refuses_worker_flags (worker_for f) = !(worker f).toBool := rfl
  simp only [prop_a_worker_is_taken_if_its_flags_are_good, h, worker_toBool]
  generalize names_address_here f SERVER = b, has_good_memory f = m, has_flag f DIRECTORY = d, has_no_value f DIRECTORY = e
  cases b <;> cases m <;> cases d <;> cases e <;> simp

#property prop_a_worker_is_as_its_flags_say by
  intro f
  simp only [prop_a_worker_is_as_its_flags_say]
  cases hs : worker f with
  | error e => simp [worker_for, hs, is_worker_told, Except.toOption]
  | ok s =>
    obtain ⟨said, e1, e2, -, e4, -⟩ := worker_iff.mp hs
    simp [worker_for, hs, is_worker_told, Except.toOption, SERVER, DIRECTORY, e1, e2, (addressOf_iff.mp e4).1]

/-! ## Memory -/

namespace Setup

/-- The memory of each role fits the largest blob, and is as its flag says. -/
theorem memory_good (f : program_flags) :
    (fits_largest_blob (server_memory (server_for f)) = true ∧ is_memory_told f (server_memory (server_for f)) = true)
      ∧ (fits_largest_blob (shard_memory (shard_for f)) = true ∧ is_memory_told f (shard_memory (shard_for f)) = true)
      ∧ (fits_largest_blob (worker_memory (worker_for f)) = true ∧ is_memory_told f (worker_memory (worker_for f)) = true) := by
  have a : fits_largest_blob (server_memory (server_for f)) = true ∧ is_memory_told f (server_memory (server_for f)) = true := by
    cases hs : server f with
    | error e => simp [server_for, hs, server_memory, Except.toOption, fits_largest_blob, is_memory_told]
    | ok s => simpa [server_for, hs, server_memory, Except.toOption] using memoryOf_fits (server_iff.mp hs).2.2.2.1
  have b : fits_largest_blob (shard_memory (shard_for f)) = true ∧ is_memory_told f (shard_memory (shard_for f)) = true := by
    cases hs : shard f with
    | error e => simp [shard_for, hs, shard_memory, Except.toOption, fits_largest_blob, is_memory_told]
    | ok s =>
      obtain ⟨said, -, -, h⟩ := shard_iff.mp hs
      simpa [shard_for, hs, shard_memory, Except.toOption] using memoryOf_fits h
  have c : fits_largest_blob (worker_memory (worker_for f)) = true ∧ is_memory_told f (worker_memory (worker_for f)) = true := by
    cases hs : worker f with
    | error e => simp [worker_for, hs, worker_memory, Except.toOption, fits_largest_blob, is_memory_told]
    | ok s =>
      obtain ⟨said, -, -, -, -, h⟩ := worker_iff.mp hs
      simpa [worker_for, hs, worker_memory, Except.toOption] using memoryOf_fits h
  exact ⟨a, b, c⟩

end Setup

#property prop_the_memory_of_a_server_shard_or_worker_fits_the_largest_blob by
  intro f
  obtain ⟨a, b, c⟩ := memory_good f
  simp [prop_the_memory_of_a_server_shard_or_worker_fits_the_largest_blob, CStyle.CCond.isTrue, a.1, b.1, c.1]

#property prop_a_server_has_memory_for_calls_in_progress by
  intro f
  have h1 := (memory_good f).1.1
  simp only [prop_a_server_has_memory_for_calls_in_progress]
  cases hs : server f with
  | error e => simp [server_for, hs, memory_for_calls, is_memory_for_calls_told, Except.toOption, fits_largest_blob]
  | ok s =>
    obtain ⟨-, -, -, -, h4, -, h2, -⟩ := server_iff.mp hs
    have h5 : (f.lookup SHARDS).isSome = s.shards.isSome := by
      rcases mapM_ok h4 with ⟨e1, e2⟩ | ⟨a, b, e1, _, e2⟩ <;> simp [SHARDS, e1, e2]
    have h3 : MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat = 1073741824 := rfl
    simp only [server_for, hs, server_memory, Except.toOption, fits_largest_blob, Option.map_some, Option.all_some, decide_eq_true_eq,
      h3] at h1
    simp only [server_for, hs, memory_for_calls, is_memory_for_calls_told, Except.toOption, fits_largest_blob, Option.map_some,
      Option.all_some, h3, h2, h5, inProgressOf]
    split <;> simp <;> omega

#property prop_the_memory_of_a_server_shard_or_worker_is_as_told by
  intro f
  obtain ⟨a, b, c⟩ := memory_good f
  simp [prop_the_memory_of_a_server_shard_or_worker_is_as_told, CStyle.CCond.isTrue, a.2, b.2, c.2]

/-! ## The machine of a worker -/

namespace Setup

theorem inName_eq : inName = may_be_in_name := by funext c; simp only [inName, may_be_in_name]
theorem inWord_eq : inWord = may_be_in_word := by funext c; simp only [inWord, may_be_in_word, inName_eq]

/-- Among parts that are not empty, words are those whose characters may all be in one. -/
theorem words_of_parts : ∀ l : List (List Char),
    (l.filter (!·.isEmpty)).all isWord = (l.filter (!·.isEmpty)).all fun place => place.all may_be_in_word
  | [] => rfl
  | part :: rest => by
    cases part with
    | nil => simpa using words_of_parts rest
    | cons c cs => simp [isWord, inWord_eq, words_of_parts rest]

/-- Exactly when the flags of a machine's name are taken, and what it is then. -/
theorem nodeOf_iff {f : program_flags} {node : Option Node} : nodeOf f = .ok node ↔ has_good_node f = true ∧
    node = (f.lookup "--node").map fun name =>
      { name, address := (f.lookup "--address").getD name, location := (f.lookup "--location").getD "" } := by
  simp only [nodeOf, has_good_node, NODE, ADDRESS, LOCATION]
  cases f.lookup "--node" with
  | none =>
    cases f.lookup "--address" <;> cases f.lookup "--location" <;>
      simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, eq_comm]
  | some name =>
    have hp : ∀ t : String, is_places t = ((Shards.parts '/' t.toList).filter (!·.isEmpty)).all isWord := fun t => by
      simp only [is_places, ← Shards.parts_eq, ← words_of_parts]
    have hw : ∀ t : String, is_word t = isWord t.toList := fun t => by simp only [is_word, isWord, inWord_eq]
    have hn : is_machine_name name = !(name.toList.isEmpty || !name.toList.all inName || decide (name.toList.length > 60)) := by
      simp only [is_machine_name, inName_eq]
      by_cases h : name.toList.length > 60
      · simp [h, Nat.not_le.mpr h]
      · cases name.toList.isEmpty <;> cases name.toList.all may_be_in_name <;> simp [h, Nat.le_of_not_gt h]
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Option.map_some, hp, hw, hn]
    generalize (name.toList.isEmpty || !name.toList.all inName || decide (name.toList.length > 60)) = unnamed,
      isWord ((f.lookup "--address").getD name).toList = reached,
      (List.filter (fun x => !x.isEmpty) (Shards.parts '/' ((f.lookup "--location").getD "").toList)).all isWord = placed
    cases unnamed <;> cases reached <;> cases placed <;> simp <;> exact eq_comm

end Setup

#property prop_a_node_is_taken_if_its_flags_are_good by
  intro f
  simp only [prop_a_node_is_taken_if_its_flags_are_good, node_for, refuses_node]
  cases hn : nodeOf f with
  | ok node => simp [(nodeOf_iff.mp hn).1, Except.toBool]
  | error e =>
    have h1 : has_good_node f = false := Bool.eq_false_iff.mpr fun h => by
      have := (nodeOf_iff (f := f)).mpr ⟨h, rfl⟩
      rw [hn] at this; cases this
    simp [h1, Except.toBool]

#property prop_a_node_is_as_its_flags_say by
  intro f
  simp only [prop_a_node_is_as_its_flags_say, node_for]
  cases hn : nodeOf f with
  | error e => simp [is_node_told, Except.toOption]
  | ok node =>
    simp only [is_node_told, NODE, ADDRESS, LOCATION, Except.toOption, Option.all_some, (nodeOf_iff.mp hn).2]
    cases f.lookup "--node" <;> simp

namespace Setup

theorem mapError_ok {α : Type} {g : String → String} {r : Except String α} {a : α} : r.mapError g = .ok a ↔ r = .ok a := by
  cases r <;> simp [Except.mapError]

theorem ofFlag_ok {α : Type} {name : String} {r : Except String α} {a : α} : ofFlag name r = .ok a ↔ r = .ok a := mapError_ok

theorem discard_ok {α : Type} {r : Except String α} {u : Unit} (h : discard r = .ok u) : ∃ a, r = .ok a := by
  cases r with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h

/-- Exactly when the number of actions at once is taken, and what it is then. -/
theorem jobs_iff {f : program_flags} {n : Nat} : number f "--jobs" 1 defaultJobs = .ok n ↔
    has_good_jobs f = true ∧ n = ((f.lookup "--jobs").bind Platform.number).getD defaultJobs := by
  simp only [number, has_good_jobs, JOBS, Platform.number_of]
  cases f.lookup "--jobs" with
  | none => simp [pure, Except.pure, eq_comm]
  | some text =>
    cases ht : Platform.number text with
    | none => simp [ht, Option.filter]
    | some k =>
      by_cases hk : k ≥ 1
      · simp [ht, Option.filter, hk, pure, Except.pure, eq_comm]
      · simp only [ht, Option.filter, hk, decide_false, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          reduceCtorEq, Option.all_some, Option.any_some, false_and]

/-- A worker has no name of a device exactly if it has no device. -/
theorem deviceNames_isEmpty (items : List Platform.Item) : (Platform.deviceNames items).isEmpty = !Platform.has_device items := by
  have hs : (Platform.deviceNames items).size = (Platform.laid items).devices.length := by
    simp [Platform.deviceNames, Platform.namesOf_length, Platform.Layout.kinds]
  rw [Bool.eq_iff_iff]
  simp [Array.isEmpty, hs, Platform.has_device]

/-- Exactly when a machine is taken, and what it is then. -/
theorem machine_iff {f : program_flags} {m : Machine} : machine f = .ok m ↔
    ((f.lookup "--jobs").isSome && (f.lookup "--devices").isSome) = false ∧ has_good_jobs f = true
      ∧ (∃ properties, Platform.readProperties (platform_said f) = .ok properties
        ∧ Platform.refusedOfWorker properties = none ∧ m.key = Platform.keyOf properties)
      ∧ (∃ items, Platform.readItems (devices_said f) = .ok items ∧ (Platform.deviceNames items).isEmpty = false)
      ∧ nodeOf f = .ok m.node ∧ (∃ items, Platform.readItems (devices_with_machine f) = .ok items)
      ∧ m.devices = devices_with_machine f := by
  constructor
  · intro h
    simp only [machine, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    next c1 =>
    split at h
    · cases h
    next properties hproperties =>
    split at h
    · cases h
    next hworker =>
    split at h
    · cases h
    next jobs hjobs =>
    split at h
    · cases h
    next items hitems =>
    split at h
    · cases h
    next hdevice =>
    split at h
    · cases h
    next node hnode =>
    split at h
    · cases h
    next hwith =>
    cases h
    obtain ⟨hgood, rfl⟩ := jobs_iff.mp hjobs
    have hr : Platform.refusedOfWorker properties = none := by
      cases hr : Platform.refusedOfWorker properties with
      | none => rfl
      | some why => exact (hworker why hr).elim
    obtain ⟨all, hall⟩ := discard_ok hwith
    have hall := mapError_ok.mp (ofFlag_ok.mp hall)
    obtain ⟨-, rfl⟩ := nodeOf_iff.mp hnode
    refine ⟨Bool.eq_false_iff.mpr c1, hgood, ⟨properties, ofFlag_ok.mp hproperties, hr, rfl⟩,
      ⟨items, ofFlag_ok.mp hitems, Bool.eq_false_iff.mpr hdevice⟩, hnode, ?_⟩
    simp only [devices_with_machine, NODE]
    cases hl : f.lookup "--node" with
    | none => rw [hl] at hall; exact ⟨⟨all, hall⟩, rfl⟩
    | some name => rw [hl] at hall; exact ⟨⟨all, hall⟩, rfl⟩
  · rintro ⟨h1, h2, ⟨properties, h3, h4, h5⟩, ⟨items, h6, h7⟩, h8, ⟨all, h9⟩, h10⟩
    obtain ⟨key, devices, node⟩ := m
    simp only at h5 h8 h10
    subst h5 h10
    obtain ⟨-, hn⟩ := nodeOf_iff.mp h8
    have hj := jobs_iff.mpr ⟨h2, rfl⟩
    have h3' : Platform.readProperties ((f.lookup "--platform").getD "") = .ok properties := h3
    have h6' : Platform.readItems ((f.lookup "--devices").getD
        (toString (((f.lookup "--jobs").bind Platform.number).getD defaultJobs) ++ toString " cpu")) = .ok items := h6
    simp only [machine, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, h1, Bool.false_eq_true,
      ↓reduceIte, h3', ofFlag, Except.mapError, h4, hj, h6', h7, h8]
    subst hn
    simp only [devices_with_machine, NODE] at h9 ⊢
    cases hl : f.lookup "--node" with
    | none => rw [hl] at h9; erw [h9]; rfl
    | some name => rw [hl] at h9; erw [h9]; rfl

/-- Whether a machine is taken, in the words of the properties. -/
theorem machine_toBool (f : program_flags) : (machine f).toBool =
    (!(has_flag f JOBS && has_flag f DEVICES) && has_good_jobs f && has_good_node f
      && (has_good_platform f && is_read_with_device (devices_said f) && is_read_as_items (devices_with_machine f))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := ok_of_toBool h
    obtain ⟨h1, h2, ⟨properties, h3, h4, -⟩, ⟨items, h6, h7⟩, h8, ⟨all, h9⟩, -⟩ := machine_iff.mp hm
    have h1' : (has_flag f JOBS && has_flag f DEVICES) = false := h1
    have hp : has_good_platform f = true := by simp [has_good_platform, Platform.properties_said_with, h3, Affinity.refuses_worker, h4]
    have hd : is_read_with_device (devices_said f) = true := by
      simpa [is_read_with_device, Platform.items_of, h6, deviceNames_isEmpty] using h7
    have ha : is_read_as_items (devices_with_machine f) = true := by
      simp [is_read_as_items, Platform.is_no_items, Platform.items_of, h9, Except.toOption]
    simp [h1', h2, (nodeOf_iff.mp h8).1, hp, hd, ha]
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := h
    cases hr : Platform.readProperties (platform_said f) with
    | error e => simp [has_good_platform, Platform.properties_said_with, hr] at h4
    | ok properties =>
      cases hi : Platform.readItems (devices_said f) with
      | error e => simp [is_read_with_device, Platform.items_of, hi] at h5
      | ok items =>
        cases ha : Platform.readItems (devices_with_machine f) with
        | error e => simp [is_read_as_items, Platform.is_no_items, Platform.items_of, ha, Except.toOption] at h6
        | ok all =>
          have hw : Platform.refusedOfWorker properties = none := by
            simpa [has_good_platform, Platform.properties_said_with, hr, Affinity.refuses_worker] using h4
          have hd : (Platform.deviceNames items).isEmpty = false := by
            simpa [is_read_with_device, Platform.items_of, hi, deviceNames_isEmpty] using h5
          exact toBool_ok ((machine_iff (m := { key := Platform.keyOf properties, devices := devices_with_machine f, node := _ })).mpr
            ⟨h1, h2, ⟨properties, hr, hw, rfl⟩, ⟨items, hi, hd⟩, nodeOf_iff.mpr ⟨h3, rfl⟩, ⟨all, ha⟩, rfl⟩)

end Setup

#property prop_a_machine_is_taken_if_what_it_says_is_read by
  intro f
  have h : refuses_machine (machine_for f) = !(machine f).toBool := rfl
  simp only [prop_a_machine_is_taken_if_what_it_says_is_read, has_good_machine_flags, can_be_read_of_machine, h,
    machine_toBool, CStyle.CCond.isTrue, id]
  generalize has_flag f JOBS = a, has_flag f DEVICES = b, has_good_jobs f = c, has_good_node f = d, has_good_platform f = e,
    is_read_with_device (devices_said f) = g, is_read_as_items (devices_with_machine f) = i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases i <;> simp

#property prop_a_machine_is_as_its_flags_say by
  intro f
  cases hm : machine f with
  | error e =>
    have e1 : machine_for f = .error e := hm
    simp [prop_a_machine_is_as_its_flags_say, e1, is_machine_told, has_node_of, Except.toOption, CStyle.CCond.isTrue]
  | ok m =>
    obtain ⟨-, -, ⟨properties, h3, -, h5⟩, -, h8, -, h10⟩ := machine_iff.mp hm
    have e1 : machine_for f = .ok m := hm
    have h8' : node_for f = .ok m.node := h8
    simp [prop_a_machine_is_as_its_flags_say, e1, is_machine_told, Platform.properties_said_with, h3, Platform.key_of, h5, h10,
        has_node_of, h8',
      Except.toOption, CStyle.CCond.isTrue]

/-! ## The arguments -/

namespace Setup

theorem nameOf_eq (argument : String) : nameOf argument = name_in argument := by simp only [nameOf, name_in]
theorem valueOf_eq (argument : String) : valueOf argument = value_in argument := by simp only [valueOf, value_in]

theorem lookup_isSome (name : String) : ∀ l : List (String × String), (l.lookup name).isSome = true ↔ name ∈ l.map (·.1)
  | [] => by simp
  | (k, v) :: rest => by
    by_cases h : name = k
    · simp [List.lookup, h]
    · have h' : (name == k) = false := by simpa using h
      simp [List.lookup, h', h, lookup_isSome name rest]

/-- One more argument, after some flags. -/
def step (names : List String) (all : List (String × String)) (arg : String) : Parse (List (String × String)) := do
  let name := nameOf arg
  if !names.contains name then throw s!"{Affinity.short name} is no flag here: there are {" ".intercalate names}"
  if (all.lookup name).isSome then throw s!"{name} is there twice"
  return (name, valueOf arg) :: all

/-- Exactly when arguments are taken after some flags, and what the flags are then. -/
theorem parse_from (names : List String) : ∀ (args : List String) (acc r : List (String × String)),
    args.foldlM (step names) acc = .ok r ↔
      ((∀ a ∈ args, names.contains (name_in a) = true ∧ name_in a ∉ acc.map (·.1)) ∧ (args.map name_in).Nodup)
        ∧ r = (args.map fun a => (name_in a, value_in a)).reverse ++ acc
  | [], acc, r => by simp [pure, Except.pure, eq_comm]
  | a :: rest, acc, r => by
    rw [List.foldlM_cons]
    by_cases h1 : names.contains (name_in a) = true
    · have h1m : name_in a ∈ names := by simpa using h1
      by_cases h2 : name_in a ∈ acc.map (·.1)
      · have h2' := (lookup_isSome _ _).mpr h2
        have e : ∃ msg, step names acc a = .error msg := by
          simp [step, nameOf_eq, h1m, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        obtain ⟨msg, e⟩ := e
        rw [e]
        constructor
        · intro h; cases h
        · rintro ⟨⟨h3, -⟩, -⟩; exact absurd h2 (h3 a (List.mem_cons_self ..)).2
      · have h2' : (acc.lookup (name_in a)).isSome = false := Bool.eq_false_iff.mpr fun h => h2 ((lookup_isSome _ _).mp h)
        have e : step names acc a = .ok ((name_in a, value_in a) :: acc) := by
          simp [step, nameOf_eq, valueOf_eq, h1m, h2', pure, Except.pure]
        rw [e]
        show rest.foldlM (step names) ((name_in a, value_in a) :: acc) = .ok r ↔ _
        rw [parse_from names rest]
        have er : (List.map (fun a => (name_in a, value_in a)) (a :: rest)).reverse ++ acc
            = (List.map (fun a => (name_in a, value_in a)) rest).reverse ++ (name_in a, value_in a) :: acc := by simp
        rw [er]
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · rintro ⟨⟨h3, h4⟩, rfl⟩
          refine ⟨⟨fun b hb => ?_, fun hm => ?_, h4⟩, rfl⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨h1, h2⟩
            · exact ⟨(h3 b hb).1, fun hm => (h3 b hb).2 (List.mem_cons_of_mem _ hm)⟩
          · obtain ⟨b, hb, eb⟩ := List.mem_map.mp hm
            exact (h3 b hb).2 (List.mem_cons.mpr (.inl eb))
        · rintro ⟨⟨h3, h4, h5⟩, rfl⟩
          refine ⟨⟨fun b hb => ⟨(h3 b (List.mem_cons_of_mem _ hb)).1, fun hm => ?_⟩, h5⟩, rfl⟩
          rcases List.mem_cons.mp hm with eb | hm
          · exact h4 (List.mem_map.mpr ⟨b, hb, eb⟩)
          · exact (h3 b (List.mem_cons_of_mem _ hb)).2 hm
    · have h1m : name_in a ∉ names := by simpa using h1
      have e : ∃ msg, step names acc a = .error msg := by
        simp [step, nameOf_eq, h1m, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      obtain ⟨msg, e⟩ := e
      rw [e]
      constructor
      · intro h; cases h
      · rintro ⟨⟨h3, -⟩, -⟩; exact absurd (h3 a (List.mem_cons_self ..)).1 h1

theorem parse_eq (names args : List String) : parseArguments names args = args.foldlM (step names) [] := by
  unfold parseArguments step
  rfl

end Setup

/-- The flags that arguments are read as, in the words of the properties. -/
theorem Setup.parse_toOption (names args : List String) : (parseArguments names args).toOption = flags_said names args := by
  have key := fun r => parse_from names args [] r
  simp only [parse_eq, flags_said, are_known, are_there_once, flags_written]
  cases hr : args.foldlM (step names) [] with
  | ok r =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := (key r).mp hr
    have h3 : ∀ x ∈ args, name_in x ∈ names := fun x hx => by simpa using (h1 x hx).1
    simp [Except.toOption, h2]
    exact h3
  | error e =>
    have hn : ¬((∀ x ∈ args, name_in x ∈ names) ∧ (args.map name_in).Nodup) := fun ⟨h1, h2⟩ => by
      have := (key _).mpr ⟨⟨fun a ha => ⟨by simpa using h1 a ha, by simp⟩, h2⟩, rfl⟩
      rw [hr] at this; cases this
    by_cases h1 : ∀ x ∈ args, name_in x ∈ names
    · have h2 : ¬(args.map name_in).Nodup := fun h => hn ⟨h1, h⟩
      simp [Except.toOption, h2]
    · simp [Except.toOption, h1]

#property prop_arguments_are_the_flags_that_are_written by
  intro names args
  simp [prop_arguments_are_the_flags_that_are_written, flags_for, are_flags, parse_toOption]

namespace Setup

theorem flagsOf_toOption (names args : List String) : (flagsOf names args).toOption = flags_said names args := by
  rw [← parse_toOption, flagsOf]
  cases parseArguments names args <;> rfl

theorem logOf_eq (f : program_flags) : logOf f = log_said f := by
  unfold logOf log_said
  rfl

theorem serverFlags_eq : serverFlags = SERVER_FLAGS := by unfold serverFlags SERVER_FLAGS; rfl
theorem shardFlags_eq : shardFlags = SHARD_FLAGS := by unfold shardFlags SHARD_FLAGS; rfl
theorem workerFlags_eq : workerFlags = WORKER_FLAGS := by unfold workerFlags WORKER_FLAGS; rfl

/-- What the program is read as, in the words of the properties. -/
theorem read_toOption (args : List String) : (read args).toOption = program_said args := by
  unfold read
  split
  next rest =>
    simp only [program_said, ← flagsOf_toOption, ← serverFlags_eq, bind, Except.bind, pure, Except.pure]
    cases flagsOf serverFlags rest with
    | error e => rfl
    | ok f => cases hs : server f <;> cases hm : machine f <;> simp [Except.toOption, logOf_eq, hs, hm]
  next rest =>
    simp only [program_said, ← flagsOf_toOption, ← shardFlags_eq, bind, Except.bind, pure, Except.pure]
    cases flagsOf shardFlags rest with
    | error e => rfl
    | ok f => cases hs : shard f <;> simp [Except.toOption, hs]
  next rest =>
    simp only [program_said, ← flagsOf_toOption, ← workerFlags_eq, bind, Except.bind, pure, Except.pure]
    cases flagsOf workerFlags rest with
    | error e => rfl
    | ok f => cases hs : worker f <;> cases hm : machine f <;> simp [Except.toOption, hs, hm]
  next h1 h2 h3 =>
    unfold program_said
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _)
    · exact absurd rfl (h3 _)
    · rfl

end Setup

#property prop_the_program_is_what_its_arguments_say by
  intro args
  simp [prop_the_program_is_what_its_arguments_say, program_for, is_program, read_toOption]

/-! ## Examples -/

#witness witness_a_server_without_flags_is_a_cache
#witness witness_a_server_runs_actions_on_this_machine_alone
#witness witness_a_server_waits_for_workers
#witness witness_a_shard_and_a_worker_are_taken
#witness witness_a_shard_has_the_memory_that_it_is_told
#witness witness_a_machine_of_a_worker_is_taken
#witness witness_a_node_is_taken
#witness witness_a_program_is_what_its_arguments_say
