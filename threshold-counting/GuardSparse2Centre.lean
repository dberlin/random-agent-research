module

public import Guard7Proj
public import GuardSparse2
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! Number coordinates in reverse order at the large centre. After dividing
by a common positive power the sign is read at the small parameter `1/T`,
so both scales admit the same increasing-order rational coefficient scan. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset GuardPanel ThresholdCounting.Guard7 Filter Polynomial Topology
noncomputable section

variable {D : Type} [Fintype D]

def exponent (k : D) : ℕ := Fintype.card D - num k

theorem exponent_injective : Function.Injective (exponent : D → ℕ) := by
  intro i j h
  have hi : num i < Fintype.card D := (Fintype.equivFin D i).isLt
  have hj : num j < Fintype.card D := (Fintype.equivFin D j).isLt
  unfold exponent at h
  apply num_injective
  omega

def centreP (v : D → ℚ) : ℚ[X] := ∑ k, C (v k) * X ^ num k

theorem centreP_coeff (v : D → ℚ) (n : ℕ) :
    (centreP v).coeff n = ∑ k, if n = num k then v k else 0 := by
  rw [centreP, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  split <;> simp

theorem centreP_high (v : D → ℚ) {n : ℕ} (h : Fintype.card D ≤ n) :
    (centreP v).coeff n = 0 := by
  rw [centreP_coeff]
  refine sum_eq_zero fun k _ => ?_
  have hk : num k < Fintype.card D := (Fintype.equivFin D k).isLt
  exact ite_eq_right (by omega : n ≠ num k)

theorem centreP_eval (v : D → ℚ) {T : ℝ} (h : 0 < T) :
    realVec v ⬝ᵥ centre exponent T = T ^ (Fintype.card D + 1) * evalR T⁻¹ (centreP v) := by
  rw [centreP, evalR_sum, mul_sum, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [evalR_mul, evalR_C, evalR_X_pow, inv_pow]
  have hk : num k < Fintype.card D := (Fintype.equivFin D k).isLt
  have he : T ^ (Fintype.card D + 1) = T ^ (exponent k + 1) * T ^ num k := by
    rw [← pow_add, show exponent k + 1 + num k = Fintype.card D + 1 by unfold exponent; omega]
  rw [he]
  change (v k : ℝ) * T ^ (exponent k + 1) = _
  have hn : T ^ num k ≠ 0 := pow_ne_zero _ h.ne'
  field_simp

/-- No lower bound on the separation from zero is needed. The clock never
stores `T` or evaluates a real projection. -/
theorem centre_sign {v : D → ℚ} (hv : v ≠ 0) {α : Type} [Finite α] (A : α → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a : α,
      decide (0 < A a + realVec v ⬝ᵥ centre exponent T) = polySign (centreP v) ∧
      A a + realVec v ⬝ᵥ centre exponent T ≠ 0 := by
  have he : realVec v ≠ 0 := by
    intro hz
    apply hv
    funext k
    have hk : (v k : ℝ) = 0 := congrFun hz k
    exact_mod_cast hk
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, decide (0 < evalR t (centreP v)) = polySign (centreP v) := by
    by_cases hp : centreP v = 0
    · simp [hp, polySign]
    exact eventually_polySign hp
  have ht : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  filter_upwards [eventually_dominate_family exponent_injective he A, ht.eventually hs,
    eventually_gt_atTop (0 : ℝ)] with T hT hsign hpos a
  refine ⟨?_, (hT a).2⟩
  rw [← hsign]
  refine Bool.decide_congr ((hT a).1.trans ?_)
  rw [centreP_eval v hpos]
  exact mul_pos_iff_of_pos_left (pow_pos hpos _)

end
end ThresholdCounting.ProjectionGuard.Sparse2
