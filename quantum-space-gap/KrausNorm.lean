module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt

/-! The Heisenberg picture of one instrument step is a contraction for the
operator norm: `‖∑ Kᵢ† Bᵢ Kᵢ‖ ≤ max ‖Bᵢ‖` when `∑ Kᵢ† Kᵢ = 1`. The observables
`Bᵢ` may differ from branch to branch. -/

@[expose] public section
namespace QuantumSpaceGap
open scoped InnerProductSpace
open ContinuousLinearMap RCLike Matrix

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

theorem sum_adjoint_comp_norm_le (T B : ι → H →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∑ i, star (T i) * T i = 1) (hB : ∀ i, ‖B i‖ ≤ M) :
    ‖∑ i, star (T i) * B i * T i‖ ≤ M := by
  have key (w : H) : ∑ i, ‖T i w‖ ^ 2 = ‖w‖ ^ 2 := by
    have h := congrArg (fun A : H →L[ℂ] H => re ⟪w, A w⟫_ℂ) hT
    simp only [_root_.sum_apply, mul_apply_eq_comp, star_eq_adjoint,
      inner_sum, adjoint_inner_right, map_sum, one_apply_eq_self,
      inner_self_eq_norm_sq] at h
    exact h
  have expand (y v : H) : re ⟪y, (∑ i, star (T i) * B i * T i) v⟫_ℂ =
      ∑ i, re ⟪T i y, B i (T i v)⟫_ℂ := by
    simp only [_root_.sum_apply, mul_apply_eq_comp, star_eq_adjoint,
      inner_sum, adjoint_inner_right, map_sum]
  refine opNorm_le_bound _ hM fun v => ?_
  let y := (∑ i, star (T i) * B i * T i) v
  have ip : ‖y‖ * ‖y‖ ≤ M * ‖v‖ * ‖y‖ := by
    calc ‖y‖ * ‖y‖ = re ⟪y, y⟫_ℂ := by rw [inner_self_eq_norm_sq, sq]
      _ = ∑ i, re ⟪T i y, B i (T i v)⟫_ℂ := expand y v
      _ ≤ ∑ i, ‖T i y‖ * (M * ‖T i v‖) := Finset.sum_le_sum fun i _ =>
          (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((B i).le_of_opNorm_le (hB i) _) (norm_nonneg _))
      _ = M * ∑ i, ‖T i y‖ * ‖T i v‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ M * (√(∑ i, ‖T i y‖ ^ 2) * √(∑ i, ‖T i v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hM
      _ = M * ‖v‖ * ‖y‖ := by
          rw [key, key, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          ring
  change ‖y‖ ≤ M * ‖v‖
  by_cases hz : ‖y‖ = 0
  · rw [hz]
    positivity
  · exact le_of_mul_le_mul_right ip (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

end Hilbert

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] {q : ℕ}

theorem kraus_norm_le (K B : ι → Matrix (Fin q) (Fin q) ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hB : ∀ i, ‖B i‖ ≤ M) :
    ‖∑ i, (K i)ᴴ * B i * K i‖ ≤ M := by
  let φ := Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)
  have hK' : ∑ i, star (φ (K i)) * φ (K i) = 1 := by
    have := congrArg φ hK
    simpa only [map_sum, map_mul, ← star_eq_conjTranspose, map_star, map_one] using this
  have main := sum_adjoint_comp_norm_le (fun i => φ (K i)) (fun i => φ (B i)) hM hK' hB
  rw [cstar_norm_def]
  simpa only [map_sum, map_mul, ← star_eq_conjTranspose, map_star] using main

theorem norm_one_matrix_le : ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := by
  rw [cstar_norm_def, map_one]
  exact norm_id_le

/-- Expectation in a unit vector is bounded by the operator norm. -/
theorem pure_pairing_le (ψ : Fin q → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (Z : Matrix (Fin q) (Fin q) ℂ) :
    ‖star ψ ⬝ᵥ (Z *ᵥ ψ)‖ ≤ ‖Z‖ := by
  let x : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 ψ
  let φ := Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)
  have e : ⟪x, φ Z x⟫_ℂ = star ψ ⬝ᵥ (Z *ᵥ ψ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have nx : ‖x‖ = 1 := by
    have h : ⟪x, x⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hψ
    have h2 : ‖x‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  calc ‖star ψ ⬝ᵥ (Z *ᵥ ψ)‖ = ‖⟪x, φ Z x⟫_ℂ‖ := by rw [e]
    _ ≤ ‖x‖ * ‖φ Z x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖φ Z‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((φ Z).le_opNorm x) (norm_nonneg _)
    _ = ‖Z‖ := by rw [nx, one_mul, mul_one]; rfl

end QuantumSpaceGap
