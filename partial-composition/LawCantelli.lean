module

public import LawVariance

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {b w : I → ℝ} {z : ℝ}

private lemma truncated (hb : ∀ i, |b i| ≤ 1) (ht : 0 < totalT w b)
    (hz : 0 < z) {c : ℝ} (hc : 0 < c) :
    lostMass w b z * (z*totalT w b+c)^2 ≤ (totalT w b)^2 + c^2 := by
  rw [← translate w hb c,lostMass,sum_mul,sum_filter]
  refine sum_le_sum fun J _ => ?_
  split
  · rename_i high
    have lt : z * totalT w b < offset w b J := (lt_div_iff₀ ht).mp high
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [lt]) _)
      (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma cancel {t c z r : ℝ} (hc : 0 < c) (eq : z*c = t)
    (bound : r * (z*t+c)^2 ≤ t^2+c^2) : r * (1+z^2) ≤ 1 := by
  subst t
  apply le_of_mul_le_mul_right _ (show 0 < (1+z^2)*c^2 by positivity)
  linarith only [bound]

/-- Cantelli's one-sided tail estimate, retaining all characters whose
    cost is exactly the cutoff. -/
theorem cantelli (hb : ∀ i, |b i| ≤ 1) (ht : 0 < totalT w b) (hz : 0 < z) :
    lostMass w b z * (1+z^2) ≤ 1 := by
  have hc : 0 < totalT w b / z := div_pos ht hz
  exact cancel hc (show z * (totalT w b / z) = totalT w b by field_simp) (truncated hb ht hz hc)

theorem budget_loss (hb : ∀ i, |b i| ≤ 1) (ht : 0 < totalT w b)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    4 * lostMass w b (Real.sqrt (4/ε^2-1)) ≤ ε^2 := by
  have pos : 0 < 4/ε^2-1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr (by nlinarith))
  have h := cantelli hb ht (Real.sqrt_pos.mpr pos)
  rw [Real.sq_sqrt pos.le,show 1+(4/ε^2-1) = 4/ε^2 by ring,← mul_div_assoc,div_le_iff₀ (by positivity),
    one_mul,mul_comm] at h
  exact h

end PartialComposition.ProductLaw.Finite
