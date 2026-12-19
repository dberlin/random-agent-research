module
public import Average

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical
variable {n : ℕ} (p : Source n) (m : Mask n)

/-- A retention event and a witness for each suffix. The witness may depend
on the reveal mask but may not inspect an input bit before its start. -/
structure Barrier (n : ℕ) where
  keep : Bits n → Prop
  test : Time n → Bits n → Prop
  covers : ∀ x, keep x → ∀ t, test t x
  suffix : ∀ t x y, (∀ i : Fin n, ¬i.val < t.val → x i = y i) → (test t x ↔ test t y)

namespace Barrier
variable (b : Barrier n)

def weight (x : Bits n) : ℝ := if b.keep x then mass p x else 0

def cost (x : Bits n) := ∑ t : Time n, exp (score p m x t) * prob p (b.test t)

lemma nonneg (x : Bits n) : 0 ≤ b.weight p x := by
  unfold weight; split <;> [exact (mass_pos p x).le; exact le_rfl]

lemma le_mass (x : Bits n) : b.weight p x ≤ mass p x := by
  unfold weight; split <;> [exact le_rfl; exact (mass_pos p x).le]

/-- Only the conditional chance of passing a suffix test is paid after each
common prefix. In particular the same mask is used on both input paths. -/
lemma load_bound (x : Bits n) (t : Time n) :
    load m (b.weight p) x t ≤ exp (score p m x t) * prob p (b.test t) := by
  have hs : cell (b.weight p) (stamp t) (stamp t x) ≤ prefixMass p x t * prob p (b.test t) := by
    rw [← prob_prefix, ← prefix_suffix_independent p t _ _ _ (b.suffix t)]
    · rw [cell, sum_filter, prob]
      refine sum_le_sum fun y _ => ?_
      simp only [stamp_eq, weight]
      by_cases hy : b.keep y
      · simp [hy,b.covers y hy t]
      · simp only [ite_eq_right hy, ite_self]
        split <;> [exact (mass_pos p y).le; exact le_rfl]
    · intro y z he
      rw [← stamp_eq, ← stamp_eq, (stamp_eq t y z).mpr he]
  rw [← load_exp, load, load, mul_assoc, cell_eq_prob]
  simp_rw [stamp_eq,prob_prefix]
  exact mul_le_mul_of_nonneg_left hs (by unfold factor; positivity)

lemma energy_le {η : ℝ} (h : ∀ x, b.keep x → b.cost p m x ≤ η) :
    energy m (b.weight p) ≤ prob p b.keep * η := by
  have he : prob p b.keep = ∑ x, b.weight p x := rfl
  rw [energy, he, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : b.keep x
  · exact mul_le_mul_of_nonneg_left
      ((sum_le_sum fun t _ => b.load_bound p m x t).trans (h x hx)) (b.nonneg p x)
  · simp [weight,hx]

end Barrier
end
end CriticalOverlap
