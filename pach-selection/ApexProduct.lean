module

public import ApexProductOne
public import ApexProductReduction
public import ApexProductRegular

namespace PachSelection

open MeasureTheory Matrix Finset Real
open scoped RealInnerProductSpace

public section

/-- A failure of Theorem 10 at the exact regular angle, including a failure of
the equality characterization, must violate the one-section estimate. The
contact system is chosen once, independently of the supporting exponents. -/
theorem apexProduct_counterexample {k : ℕ} (hk : 0 < k)
    (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (p : EuclideanSpace ℝ (Fin k))
    (hx : (ballAugment x).det ≠ 0)
    (hfail : ¬ ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤
        ballKappa k * regularSolidAngle k ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ =
        ballKappa k * regularSolidAngle k ↔ p = 0 ∧ ApexRegular x))) :
    ‖p‖ < 1 ∧ ∃ (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
        (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)),
      (∀ i j, i ≠ j → 0 < t i j) ∧ (∀ i, z i = p + ∑ j, t i j • (x j - x i)) ∧
      (∀ i, ‖z i‖ = 1) ∧
      (∀ i j, i ≠ j → (k : ℝ) * t i j * ⟪z i, x j - x i⟫ = 1 - ⟪p,z i⟫) ∧
      ∀ α r : ℝ, 0 < α → 0 < r → r ≤ 1/2 → ∃ i,
        ballKappa k * regularSolidAngle k * (apexPyramidRatio x t i * (1 - ⟪p,z i⟫) ^ r) ^ α <
          ballConeVolume x i p := by
  have hC := mul_pos (ballKappa_pos hk) (regularSolidAngle_pos hk)
  apply apexProduct_obstruction hk x p hx hC
  have hne : ¬ (p = 0 ∧ ApexRegular x) := by
    rintro ⟨rfl, hr⟩
    exact hfail ⟨(apexProduct_regular hk hr).le, iff_of_true (apexProduct_regular hk hr) ⟨rfl, hr⟩⟩
  rcases lt_trichotomy ((ballKappa k * regularSolidAngle k) ^ (k+1))
      (∏ i, ballConeVolume x i p) with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hne⟩
  · have hl := rpow_lt_rpow (prod_nonneg fun i _ => show 0 ≤ ballConeVolume x i p from
      measureReal_nonneg) h (by positivity : 0 < (↑(k+1 : ℕ) : ℝ)⁻¹)
    rw [pow_rpow_inv_natCast hC.le (Nat.succ_ne_zero k)] at hl
    exact (hfail ⟨hl.le, iff_of_false hl.ne hne⟩).elim

end

#check apexProduct_counterexample
#print axioms apexProduct_counterexample

#check tree_det_rigidity
#print axioms tree_det_rigidity
#check exists_apex_contacts
#print axioms exists_apex_contacts
#check apexProduct_bound
#print axioms apexProduct_bound
#check apexProduct_obstruction
#print axioms apexProduct_obstruction
#check regularSolidAngle_pos
#print axioms regularSolidAngle_pos
#check ballConeVolume_regular
#print axioms ballConeVolume_regular
#check apexProduct_regular
#print axioms apexProduct_regular
#check apexProduct_one
#print axioms apexProduct_one

end PachSelection
