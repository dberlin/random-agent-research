module

public import ForcedClock

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM Multi.ParityEdges Multi.BudgetPins Multi.QueryTail

variable {b p : ℕ}

/-- A realizable reverse prefix must give the actual answer to
    every query it passes. There are no extensions past the leaf. -/
def Legal (next : List Bool → Option (Query b)) (x : Cube b) : List Bool → Prop
  | [] => True
  | v :: h => Legal next x h ∧ ∃ q, next h = some q ∧ evalQuery q x = v

/-- Every completion of the current pins follows the very same path.
    This includes constants and clauses containing both polarities. -/
theorem walk_legal (next : List Bool → Option (Query b)) (a : Pins b) (t : ℕ) :
    let s := walk next (a,[]) t
    ∀ x, Respects s.1 x → Legal next x s.2 := by
  induction t with
  | zero => exact fun _ _ => trivial
  | succ t ih =>
    let s := walk next (a,[]) t
    change ∀ x, Respects (advance s (next s.2)).1 x → Legal next x (advance s (next s.2)).2
    cases e : next s.2 with
    | none => exact ih
    | some q =>
      intro x hx
      obtain ⟨prev,answer⟩ := (query_spec s.1 q).2 x hx
      exact ⟨ih x prev,q,e,answer⟩

/-- The query transducer need not report anything meaningful on an
    impossible branch. On a missing row only the empty prefix is legal.
    A leaf is represented by an empty packet, not a spurious answer. -/
def ListsLegal (f : List Bool → List Bool) (n : ℕ) (ts : List (QueryTree b p)) : Prop :=
  ∀ i, i < b → ∀ h : List Bool, h.length ≤ b → (∃ x, Legal (lookup ts i) x h) →
    f (request n i h) = pack (packet (lookup ts i h))

theorem ListsAt.legal {f : List Bool → List Bool} {n : ℕ} {ts : List (QueryTree b p)}
    (h : ListsAt f n ts) : ListsLegal f n ts := fun i hi ys hy _ => h i hi ys hy

theorem ListsLegal.read {f : List Bool → List Bool} {n : ℕ} {ts : List (QueryTree b p)}
    (h : ListsLegal f n ts) {i t : ℕ} (hi : i < b) (a : Pins b) (ht : t < b) :
    let s := walk (lookup ts i) (a,[]) t
    f (request n i s.2) = pack (packet (lookup ts i s.2)) := by
  let s := walk (lookup ts i) (a,[]) t
  have len : s.2.length ≤ b := (walk_length _ _ _).trans (by simpa using ht.le)
  exact h i hi s.2 len ⟨s.1.word,walk_legal _ _ _ _ (fun _ _ => rfl)⟩

end Multi.Hard.Path
