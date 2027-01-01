module

public import spec.claims.Addresses
import all spec.claims.Addresses
import all impl.Shards

/-! Proves the properties of `spec.claims.Addresses`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Addresses

public section

namespace Shards

/-- The parts are what `List.splitOn` gives. -/
theorem parts_eq (sep : Char) : ∀ l : List Char, parts sep l = l.splitOn sep
  | [] => by simp [parts, List.splitOn_nil]
  | c :: rest => by
    rw [parts, parts_eq sep rest, List.splitOn_cons_eq_ite_modifyHead]
    by_cases h : c = sep
    · simp [h]
    · have hne := List.splitOn_ne_nil sep rest
      cases hs : rest.splitOn sep with
      | nil => exact absurd hs hne
      | cons first others => simp [h, List.modifyHead]

theorem parts_single {sep : Char} {l : List Char} (h : sep ∉ l) : parts sep l = [l] := by
  rw [parts_eq, List.splitOn_eq_singleton h]

theorem parts_append {sep : Char} {l : List Char} (h : sep ∉ l) (rest : List Char) :
    parts sep (l ++ sep :: rest) = l :: parts sep rest := by
  rw [parts_eq, parts_eq, List.splitOn_append_cons_self_of_not_mem h]

/-- Digits are read as the number that they stand for. -/
theorem numberIn_digits : ∀ (t : List Char) (digit : Bool) (n : Nat), t.all Char.isDigit = true →
    numberIn digit n t = if t.isEmpty then (if digit then some n else none)
      else some (t.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) n)
  | [], digit, n, _ => by simp [numberIn]
  | c :: rest, digit, n, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : c ≠ '_' := fun e => by rw [e] at h; exact absurd h.1 (by decide)
    rw [numberIn]
    simp only [hc, h.1, ↓reduceIte]
    rw [numberIn_digits rest true _ h.2]
    cases rest <;> simp

/-- What is read as a number is of digits. -/
theorem numberIn_form : ∀ (t : List Char) (digit : Bool) (n m : Nat), numberIn digit n t = some m →
    (t.all fun c => c.isDigit || c == '_') = true ∧ (digit = true ∨ t.any Char.isDigit = true)
  | [], digit, n, m, h => by
    cases digit <;> simp_all [numberIn]
  | c :: rest, digit, n, m, h => by
    rw [numberIn] at h
    by_cases hc : c = '_'
    · simp only [hc, ↓reduceIte] at h
      cases digit with
      | false => simp at h
      | true =>
        obtain ⟨h1, h2⟩ := numberIn_form rest false n m (by simpa using h)
        simp [hc, h1]
    · simp only [hc, ↓reduceIte] at h
      by_cases hd : c.isDigit = true
      · simp only [hd, ↓reduceIte] at h
        obtain ⟨h1, -⟩ := numberIn_form rest true _ m h
        simp [hd, h1]
      · simp only [hd] at h; cases h

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ x ∈ l, (f x).isSome = true
  | [], r, h => by
    have : r = [] := by simpa [List.mapM_nil, pure] using h.symm
    simp [this]
  | x :: rest, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, bind] at h
    | some y =>
      cases hr : rest.mapM f with
      | none => simp [hx, hr, bind] at h
      | some ys =>
        have : r = y :: ys := by simpa [hx, hr, bind, pure] using h.symm
        obtain ⟨h1, h2⟩ := mapM_some hr
        refine ⟨by simp [this, h1], fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [hx]
        · exact h2 a ha

/-- Characters as text are read as the characters. -/
theorem readAddress_ofList (t : List Char) : readAddress (String.ofList t) = addressIn t := by simp [readAddress]
theorem readNames_ofList (t : List Char) : readNames (String.ofList t) = (parts ',' t).mapM addressIn := by simp [readNames]

/-- A number as people write it has digits alone, and is read as what they stand for. -/
theorem number_read {t : List Char} (h : is_number t = true) :
    numberIn false 0 t = some (number_written t) ∧ ∀ c ∈ t, c.isDigit = true := by
  simp only [is_number, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hd := h.1.2
  refine ⟨?_, fun c hc => List.all_eq_true.mp hd c hc⟩
  rw [numberIn_digits t false 0 hd, h.1.1]
  rfl

theorem no_sep {t : List Char} (h : ∀ c ∈ t, c.isDigit = true) (sep : Char) (hs : sep.isDigit = false) : sep ∉ t :=
  fun hm => by rw [h sep hm] at hs; cases hs

end Shards

open Shards

#property prop_an_address_is_read_as_it_is_written by
  intro a b c d port
  simp only [prop_an_address_is_read_as_it_is_written]
  split
  · rfl
  · next hn =>
    have hn : is_number a = true ∧ is_number b = true ∧ is_number c = true ∧ is_number d = true ∧ is_number port = true := by
      simpa [CStyle.CCond.isTrue, and_assoc] using hn
    obtain ⟨ha, hb, hc, hd, hp⟩ := hn
    obtain ⟨na, da⟩ := number_read ha
    obtain ⟨nb, db⟩ := number_read hb
    obtain ⟨nc, dc⟩ := number_read hc
    obtain ⟨nd, dd⟩ := number_read hd
    obtain ⟨np, dp⟩ := number_read hp
    have colon : ':' ∉ a ++ '.' :: (b ++ '.' :: (c ++ '.' :: d)) := by
      have := no_sep da ':' (by decide); have := no_sep db ':' (by decide)
      have := no_sep dc ':' (by decide); have := no_sep dd ':' (by decide)
      simp_all
    have e1 : parts ':' (address_written a b c d port) = [a ++ '.' :: (b ++ '.' :: (c ++ '.' :: d)), port] := by
      have : address_written a b c d port = (a ++ '.' :: (b ++ '.' :: (c ++ '.' :: d))) ++ ':' :: port := by
        simp [address_written]
      rw [this, parts_append colon, parts_single (no_sep dp ':' (by decide))]
    have e2 : parts '.' (a ++ '.' :: (b ++ '.' :: (c ++ '.' :: d))) = [a, b, c, d] := by
      rw [parts_append (no_sep da '.' (by decide)), parts_append (no_sep db '.' (by decide)),
        parts_append (no_sep dc '.' (by decide)), parts_single (no_sep dd '.' (by decide))]
    have e3 : address_in (address_written a b c d port) =
        if number_written port ≥ 65536 then none
        else if number_written a < 256 ∧ number_written b < 256 ∧ number_written c < 256 ∧ number_written d < 256 then
          some ((number_written a).toUInt32 <<< 24 ||| (number_written b).toUInt32 <<< 16 ||| (number_written c).toUInt32 <<< 8
            ||| (number_written d).toUInt32, (number_written port).toUInt16)
        else none := by
      simp only [address_in, readAddress_ofList, addressIn, e1, e2, np, List.mapM_cons, List.mapM_nil, na, nb, nc, nd, bind,
        Option.bind, pure]
      by_cases h1 : number_written a < 256 <;> by_cases h2 : number_written b < 256 <;> by_cases h3 : number_written c < 256 <;>
        by_cases h4 : number_written d < 256 <;> simp [h1, h2, h3, h4]
    rw [e3]
    by_cases hport : number_written port ≥ 65536
    · simp [CStyle.CCond.isTrue, is_less_than, is_no_address, hport, Nat.not_lt.mpr hport]
    · by_cases h1 : number_written a < 256 <;> by_cases h2 : number_written b < 256 <;> by_cases h3 : number_written c < 256 <;>
        by_cases h4 : number_written d < 256 <;>
        simp [CStyle.CCond.isTrue, is_less_than, is_no_address, hport, Nat.lt_of_not_ge hport, h1, h2, h3, h4, address_of, port_of,
          byte_of, port_written]

/-- What is read as a number is of digits, in the words of the properties. -/
theorem Shards.number_of_digits {t : List Char} {m : Nat} (h : numberIn false 0 t = some m) : is_of_digits t = true := by
  obtain ⟨h1, h2⟩ := numberIn_form t false 0 m h
  simp only [is_of_digits, Bool.and_eq_true]
  exact ⟨h2.resolve_left (by simp), h1⟩

theorem Shards.addressIn_form {t : List Char} {r : UInt32 × UInt16} (h : addressIn t = some r) :
    has_form_of_address t = true := by
  simp only [addressIn, bind, Option.bind, pure] at h
  split at h
  next address port hparts =>
    rw [parts_eq] at hparts
    cases hn : numberIn false 0 port with
    | none => simp [hn] at h
    | some n =>
      simp only [hn] at h
      split at h
      · cases h
      split at h
      · cases h
      next _ _ bytes hm =>
        obtain ⟨hlen, hall⟩ := mapM_some hm
        have h4 : bytes.length = 4 := by
          simp only at h
          split at h
          · rfl
          · cases h
        rw [parts_eq] at hlen hall
        have hparts' : ∀ part ∈ address.splitOn '.', is_of_digits part = true := fun part hp => by
          have := hall part hp
          cases hx : numberIn false 0 part with
          | none => simp [hx] at this
          | some m => exact number_of_digits hx
        simp only [has_form_of_address, hparts, List.all_cons, Bool.and_eq_true, beq_iff_eq]
        exact ⟨by omega, number_of_digits hn, List.all_eq_true.mpr hparts'⟩
  · cases h

#property prop_only_what_has_the_form_is_an_address by
  intro t
  cases hr : addressIn t with
  | none => simp [prop_only_what_has_the_form_is_an_address, address_in, readAddress_ofList, hr, is_no_address]
  | some r =>
    simp [prop_only_what_has_the_form_is_an_address, address_in, readAddress_ofList, hr, is_no_address, addressIn_form hr,
      CStyle.CCond.isTrue]

#property prop_a_list_without_a_comma_is_one_address by
  intro t
  simp only [prop_a_list_without_a_comma_is_one_address]
  split
  · rfl
  · next hc =>
    have hc : ',' ∉ t := by simpa [has_comma, CStyle.CCond.isTrue] using hc
    have e : addresses_in t = one_read (address_in t) := by
      simp only [addresses_in, address_in, readNames_ofList, readAddress_ofList, parts_single hc, List.mapM_cons, List.mapM_nil,
        one_read]
      cases addressIn t <;> rfl
    simp [e, are_same_addresses]

#property prop_a_list_with_commas_is_read_one_address_after_the_other by
  intro t rest
  simp only [prop_a_list_with_commas_is_read_one_address_after_the_other]
  split
  · rfl
  · next hc =>
    have hc : ',' ∉ t := by simpa [has_comma, CStyle.CCond.isTrue] using hc
    have e : addresses_in (with_comma t rest) = read_before (address_in t) (addresses_in rest) := by
      simp only [addresses_in, address_in, readNames_ofList, readAddress_ofList, with_comma, parts_append hc, List.mapM_cons,
        read_before]
      cases addressIn t with
      | none => rfl
      | some first => cases (parts ',' rest).mapM addressIn <;> rfl
    simp [e, are_same_addresses]

#witness witness_the_usual_place_is_read
