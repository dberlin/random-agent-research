module

public import ParityMinima

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice
open LocalRead Signal
variable {N : ℕ}

/-- The schedule is stored in reverse. The empty suffix has zero charge;
    the final expansion has already been removed by taking the tail. -/
def affineChecks (v : Valid N) : List ℕ → Prop
  | [] => True
  | t::l => affineChecks v l ∧ (charge v l = 1 →
      0 ∈ affineSpan (ZMod 2) (optimalSlots v t l))

lemma affine_checks (v : Valid N) (large : 16 ≤ depth N) (L : List ℕ) (fit : Fits N L)
    (chain : L.IsChain (fun x y => 2*y+1 ≤ 3*x)) : clears v L ↔ affineChecks v L := by
  induction L with
  | nil => exact Iff.rfl
  | cons t l ih =>
    rw [clears,affineChecks,ih fit.tail.1 chain.tail,← neutral_iff v large]
    by_cases empty : l = []
    · subst l
      obtain ⟨g,h,e⟩ := local_exact v (label_room large fit chain)
      simp only [empty_neutral v h e,implies_true]
    rw [charge,ite_eq_right empty]

/-- The term-correction theorem with the ordinary affine span over F₂
    of the actual slot coefficient vectors. No tariff table is assumed. -/
theorem product_criterion (large : 16 ≤ depth N) :
    let v := valid large
    let A := cost v 0 (plan N)
    let p := oddCount v (plan N).tail
    ∃ T, (∀ d, Recovers large d ↔ T ≤ d) ∧ A ≤ T ∧
      (16*groups N)^p * T ≤ (16*groups N+33)^p * A ∧
      (T = A ↔ affineChecks v (plan N).tail) := by
  obtain ⟨T,h,e⟩ := exact_product large
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  have fit : Fits N (plan N) := total.le
  have tail : Fits N (plan N).tail ∧
      (plan N).tail.IsChain (fun x y => 2*y+1 ≤ 3*x) := by
    cases eq : plan N with
    | nil => rw [eq] at fit chain; exact ⟨fit,chain⟩
    | cons t l => rw [eq] at fit chain; exact ⟨fit.tail.1,chain.tail⟩
  exact ⟨T,h,e.lower,e.upper,e.exact_iff.trans
    (affine_checks _ large _ tail.1 tail.2)⟩

end PartialComposition.Secret.Linear.ParityPrice
