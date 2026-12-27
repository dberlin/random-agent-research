module

public import PachLight
public import PachCentered
public import PachCap
public import PachEntropy

/-! Construct the physical shift law for each normalized transversal. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Metric Module Real WithLp Finset
open scoped Pointwise ENNReal

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {C x t h L V₀ : ℝ}

/-- The squared semiaxis budget uses exactly the other rows of the actual transversal. -/
theorem lightRows_basis (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (j : {l // l ≠ i}) :
    lightRows D i (EuclideanSpace.basisFun _ ℝ j) = toLp 2 (D j) := by
  rw [lightRows_apply, EuclideanSpace.basisFun_apply, sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

/-- With the ambient volume paid by the entropy estimate, the denominator is precisely
    the volume canceled by `weighted_light_probability`. -/
theorem NormalizedRows.light_law {c : CappedRows p v m C} (n : NormalizedRows c x)
    (hd : 1 < d) (ht : 0 < t) (hh : 0 < h) (hL : 0 < L) (hV : 0 < V₀)
    (Q : ∀ i : Fin d, Set (ShiftSpace i)) (hQ : ∀ i, IsCompact (Q i))
    (hcQ : ∀ i, Convex ℝ (Q i)) (h0Q : ∀ i, 0 ∈ interior (Q i))
    (hmean : ∀ i, ∫ z in Q i, z = 0) (hR : ∀ i, Q i ⊆ closedBall 0 (L / √d))
    (hvol : ∀ i, V₀ ≤ volume.real (Q i)) :
    ∀ (J : ∀ i, ι i) i, ∃ μ : Measure (ShiftSpace i), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ Q i ∧ lightRows (Matrix.of fun i => n.z i (J i)) i z ∈ h • n.A i) ∧
      ‖∫ z, z ∂μ‖ ≤ t ∧ μ ≤ ENNReal.ofReal
        (shiftEntropy d (exp (-x)) h L t * ballKappa d / V₀ / volume.real (n.A i)) • volume := by
  intro J i
  let D := Matrix.of fun k => n.z k (J k)
  have hk : Fintype.card {l : Fin d // l ≠ i} + 1 = d := by
    rw [← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe i), Fintype.card_fin]
  have hw : 0 < finrank ℝ (ShiftSpace i) := by
    unfold ShiftSpace
    rw [finrank_euclideanSpace]; omega
  refine centered_shift_scaled (Q i) (n.A i) (lightRows D i) hw (hQ i) (hcQ i) (h0Q i)
    (hmean i) (hR i) (n.compact i) (n.convex i) (n.interior_zero i) (n.symmetric i)
    ht hh hV (hvol i) ?_
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hB (j : {l : Fin d // l ≠ i}) :
      ‖lightRows D i (EuclideanSpace.basisFun _ ℝ j)‖ ≤ (exp (-x))⁻¹ := by
    rw [lightRows_basis]; exact n.norm j (J j)
  have hcost := shift_density_entropy (lightRows D i) (EuclideanSpace.basisFun _ ℝ)
    (by omega) (by omega) hB (Q := Q i) (L := L) (by rw [hdim]; exact hR i)
    (c.compact i) (n.subset i) (by rw [hdim]; exact n.vol i)
    (n.r_pos i) (n.r_le i) (exp_pos _) hh hL ht
  rw [hdim] at hcost
  exact hcost

end PachSelection
