module

public import spec.claims.Progress.Rules
import all spec.claims.Progress.Rules

/-! What `impl.proofs.spec.claims.Progress` proves the properties of `spec.claims.Progress` from: what is so of what a client is told
after any events. -/

public section

namespace Progress

theorem rank_le_two (stage : Option Stage) : rank stage ≤ 2 := by
  rcases stage with _ | _ | _ <;> simp [rank]

/-- What is so at all times: the client was told no more than was heard, and no more often than there are stages up to the one that
it was told. -/
structure Inv (s : State) (told : List Stage) : Prop where
  heard : rank s.told ≤ rank s.heard
  few : told.length ≤ rank s.told

theorem Inv.first : Inv {} [] := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Inv.step {s : State} {told : List Stage} (h : Inv s told) (e : Event) : Inv (s.step e).1 (told ++ (s.step e).2.toList) := by
  obtain ⟨h1, h2⟩ := h
  rcases s with ⟨heard, was, over⟩
  rcases heard with _ | _ | _ <;> rcases was with _ | _ | _ <;> cases over <;> rcases e with (_ | _) | _ | _ | _ <;>
    simp_all [State.step, rank] <;> constructor <;> simp_all [rank]

theorem after_append (events : List Event) (e : Event) :
    after (events ++ [e]) = (((after events).1.step e).1, (after events).2 ++ ((after events).1.step e).2.toList) := by
  simp [after, List.foldl_append]

theorem after_inv (events : List Event) : Inv (after events).1 (after events).2 := by
  have from_any : ∀ (events : List Event) (p : State × List Stage), Inv p.1 p.2 →
      Inv (events.foldl (fun (p : State × List Stage) e => ((p.1.step e).1, p.2 ++ (p.1.step e).2.toList)) p).1
        (events.foldl (fun (p : State × List Stage) e => ((p.1.step e).1, p.2 ++ (p.1.step e).2.toList)) p).2 := by
    intro events
    induction events with
    | nil => exact fun _ h => h
    | cons e rest ih => exact fun p h => ih _ (h.step e)
  exact from_any events _ .first

end Progress
