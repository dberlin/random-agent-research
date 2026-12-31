module

public import WorstThreshold
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead ParityPrice
open scoped Classical
variable {N : ℕ} {X : Board N}

lemma ratio (large : 16 ≤ depth N) (h : Separated X) :
    (1 + 1/(10*(groups N:ℝ)))^((plan N).length-2) ≤
      (threshold h:ℝ) / product X (plan N) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  have pos : 0 < (product X (plan N):ℝ) := by exact_mod_cast product_pos large h (plan N) total.le chain
  obtain ⟨S,e,det⟩ := (attained large h).1
  apply (le_div_iff₀ pos).mpr
  rw [← e]
  exact projection large h S det

/-- The worst-case half of the change-of-basis statement. The matrix is
    for this very schedule and has the required physical distance. The
    global price is attained, and each factor of A is the true local price.
    No claim is made that the matrix is produced by greedy tie breaking. -/
theorem term_basis_worst (large : 16 ≤ depth N) :
    ∃ (X : Board N) (h : Separated X),
      (∀ g : Mask (labels N), (∃ x, g.val x ≠ 1) → 4*groups N/11+1 ≤ (support X g).card) ∧
      (∀ l, Room N l → IsLeast {a | ∃ J : Finset (Group N), J.card = a ∧ Stops X l J} (amount X l)) ∧
      IsLeast (prices h) (threshold h) ∧ 0 < product X (plan N) ∧
      1 + (((plan N).length-2:ℕ):ℝ)/(10*groups N) ≤
        (1 + 1/(10*(groups N:ℝ)))^((plan N).length-2) ∧
      (1 + 1/(10*(groups N:ℝ)))^((plan N).length-2) ≤ (threshold h:ℝ) / product X (plan N) := by
  obtain ⟨X,h⟩ := separated (dimensions large).1 (dimensions large).2
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  refine ⟨X,h,distance h,fun _ r => exact_local h r,attained large h,
    product_pos large h _ total.le chain,?_,ratio large h⟩
  rw [← mul_one_div]
  exact one_add_mul_le_pow (by linarith [show 0 ≤ 1/(10*(groups N:ℝ)) by positivity]) _

end PartialComposition.Secret.Linear.Worst
