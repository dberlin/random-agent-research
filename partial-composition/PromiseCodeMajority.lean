module

public import PromiseCodeSamples

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical
namespace Majority

/-- Linear lower bound for majority without the middle layer. Both the
permutation symmetrization and the approximation obstruction are finite. -/
theorem lower {h D : ℕ} (big : 2 ≤ h) {p : Cube (Fin (2*(100*h))) → ℝ}
    (deg : Deg (ordinary _).coord D p) (fit : MajorityFit p) : h ≤ D := by
  by_contra! bad
  obtain ⟨P,d,e⟩ := layers deg fit
  let O := C (1/2:ℝ) * (P - P.comp (-X))
  have eval (t : ℝ) : O.eval t = (P.eval t-P.eval (-t))/2 := by
    simp only [O,eval_mul,eval_C,eval_sub,eval_comp,eval_neg,eval_X]
    ring
  apply obstruction big O
  · apply lt_of_le_of_lt _ bad
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le d
    exact natDegree_comp_le.trans ((mul_le_of_le_one_right (Nat.zero_le _)
      (by rw [natDegree_neg,natDegree_X])).trans d)
  · intro t
    rw [eval,eval,neg_neg]
    ring
  intro j pos cap
  obtain ⟨x,a,y,b⟩ := realize cap
  have jp : (1:ℝ) ≤ j := by exact_mod_cast pos
  have u := (e x).1 (by rw [a]; exact jp)
  have v := (e y).2 (by rw [b]; linarith)
  rw [a,abs_le] at u
  rw [b,abs_le] at v
  rw [eval]
  constructor <;> linarith

end Majority

end PartialComposition.Unbounded.PromiseCode
