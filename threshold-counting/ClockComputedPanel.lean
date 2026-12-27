module

public import Clock2Roster

/-! Pass the two computed precisions and the actual deduplicated roster
into supported compression. The equalities only transport bounds and indices. -/
@[expose] public section
namespace ThresholdCounting.ProductPanel

def stored {P : Type} (r : Roster P) (l : List P) (h : l = r.items) : Roster P :=
  Roster.fromList l (by rw [h]; exact List.cons_ne_nil _ _) (by rw [h]; exact r.unique)
    (fun p => by rw [h]; exact r.all p)

private theorem stored_eq {P : Type} (r : Roster P) (l : List P) (h : l = r.items) :
    stored r l h = r := by
  subst l
  cases r
  rfl

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (b : K → ℕ) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) (read : (r : Σ i, J i) → Word A → Counted ℤ)
    (params : ℚ × ℕ) (rows : List (Tests b ε))
    (hp : params = (precision b ε,
      phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)))
    (hr : rows = (panelRoster ko b he).items)

/-- The roster and scalar precisions are data. The reference roster occurs
only in the type and in erased proofs of validity and output length. -/
def computedPanel (params : ℚ × ℕ) (rows : List (Tests b ε))
    (hp : params = (precision b ε,
      phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)))
    (hr : rows = (panelRoster ko b he).items) :
    Counted (Fin (count io.items.length (panelRoster ko b he).items.length (precision b ε)) → Word A) :=
  let roster := stored (panelRoster ko b he) rows hr
  let tests := fun u : Tests b ε => terms.items.map fun r =>
    (⟨(f r.1 r.2).scope, fun x => cphaseEval ko.items params.2 u.1 u.2.val.val (read r x) r.1⟩ : CFactor A)
  let result := csupported w letters io d params.1 (by rw [hp]; exact precision_pos b he) roster tests
  let len : count io.items.length (panelRoster ko b he).items.length (precision b ε) =
      count io.items.length roster.items.length params.1 := by
    unfold roster
    rw [stored_eq, hp]
  ⟨fun j => result.val (Fin.cast len j), result.cost⟩

include hp hr in
theorem computedPanel_eq :
    computedPanel w letters io ko terms b he f read params rows hp hr =
      csupported w letters io d (precision b ε) (precision_pos b he)
        (panelRoster ko b he) (ccompile ko terms ε f read) := by
  subst params rows
  rfl

end ThresholdCounting.ProductPanel
