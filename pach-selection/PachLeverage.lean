module

public import Mathlib

/-! Cofactor leverage and payment for one determinant factor (§4.1). -/

@[expose] public section

namespace PachSelection

open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- The squared coordinate norms of an orthonormal basis sum to the dimension
and control evaluation on the entire subspace. -/
theorem exists_coordinateLeverage (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    ∃ s : Ω → ℝ, (∀ b, 0 ≤ s b) ∧ (∑ b, s b) = Module.finrank ℝ V ∧
      ∀ (y : V) (b : Ω), (y.val b) ^ 2 ≤ s b * ‖y‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ V
  refine ⟨fun b => ∑ j, ((e j).val b) ^ 2, fun b => sum_nonneg fun j _ => sq_nonneg _, ?_, ?_⟩
  · rw [sum_comm]
    have h (j) : ∑ b, ((e j).val b) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      change ‖e j‖ ^ 2 = 1
      rw [e.orthonormal.1 j, one_pow]
    simp [h]
  · intro y b
    let g : V →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.val b
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hy := congrArg g (e.sum_repr y)
    simp only [map_sum, map_smul, smul_eq_mul] at hy
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => e.repr y j) (fun j => g (e j))
    rw [hy, ← EuclideanSpace.real_norm_sq_eq, e.repr.norm_map, mul_comm] at hc
    exact hc

/-- Cofactor leverage for arbitrary nonnegative weights. The profile map can
have a kernel; a zero-weight outcome costs nothing and needs no bound. -/
theorem exists_cofactorLeverage (q : Ω → ℝ) (a : Ω → ι → ℝ) (hq : ∀ b, 0 ≤ q b) :
    ∃ ℓ : Ω → ℝ, (∀ b, 0 ≤ ℓ b) ∧ (∑ b, q b * ℓ b) ≤ Fintype.card ι ∧
      ∀ (x : ι → ℝ) (b : Ω), 0 < q b →
        (x ⬝ᵥ a b) ^ 2 ≤ ℓ b * ∑ c, q c * (x ⬝ᵥ a c) ^ 2 := by
  let T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω :=
    { toFun := fun x => WithLp.toLp 2 (fun b => √(q b) * (x ⬝ᵥ a b))
      map_add' := by intro x y; ext b; simp [add_dotProduct, mul_add]
      map_smul' := by intro r x; ext b; simp [smul_dotProduct, mul_left_comm] }
  obtain ⟨s, hs, hsum, heval⟩ := exists_coordinateLeverage (LinearMap.range T)
  refine ⟨fun b => s b / q b, fun b => div_nonneg (hs b) (hq b), ?_, ?_⟩
  · calc
      ∑ b, q b * (s b / q b) ≤ ∑ b, s b := by
        refine sum_le_sum fun b _ => ?_
        rcases (hq b).eq_or_lt with hb | hb
        · simpa [← hb] using hs b
        · exact (mul_div_cancel₀ (s b) hb.ne').le
      _ = Module.finrank ℝ (LinearMap.range T) := hsum
      _ ≤ Fintype.card ι := by
        exact_mod_cast (by simpa using T.finrank_range_le :
          Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card ι)
  · intro x b hb
    have h := heval ⟨T x, LinearMap.mem_range_self T x⟩ b
    change (√(q b) * (x ⬝ᵥ a b)) ^ 2 ≤ s b * ‖T x‖ ^ 2 at h
    rw [mul_pow, Real.sq_sqrt (hq b), EuclideanSpace.real_norm_sq_eq] at h
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, mul_pow,
      Real.sq_sqrt (hq _)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]
    exact h

/-- The square-root cost of leverage under the other rows' law. -/
theorem sqrt_leverage_average {q ℓ : Ω → ℝ} {d : ℝ} (hq : ∀ b, 0 ≤ q b)
    (hqsum : ∑ b, q b = 1) (hℓ : ∀ b, 0 ≤ ℓ b) (hcost : ∑ b, q b * ℓ b ≤ d) :
    ∑ b, q b * √(ℓ b) ≤ √d := by
  calc
    ∑ b, q b * √(ℓ b) = ∑ b, √(q b) * √(q b * ℓ b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [Real.sqrt_mul (hq b), ← mul_assoc, Real.mul_self_sqrt (hq b)]
    _ ≤ √(∑ b, q b) * √(∑ b, q b * ℓ b) :=
      Real.sum_sqrt_mul_sqrt_le univ hq (fun b => mul_nonneg (hq b) (hℓ b))
    _ ≤ √d := by rw [hqsum, Real.sqrt_one, one_mul]; exact Real.sqrt_le_sqrt hcost

/-- Combine the row balance bound and leverage to pay for one factor. -/
theorem cofactor_payment {r p Z R ℓ D : ℝ} (hr : 0 ≤ r) (hZ : 0 ≤ Z) (hℓ : 0 ≤ ℓ)
    (hbal : r * √R ≤ p * √Z) (hlev : D ^ 2 ≤ ℓ * R) :
    r * |D| ≤ p * √(Z * ℓ) := by
  calc
    r * |D| ≤ r * √(ℓ * R) := mul_le_mul_of_nonneg_left
      (by rw [← Real.sqrt_sq_eq_abs D]; exact Real.sqrt_le_sqrt hlev) hr
    _ = r * √R * √ℓ := by rw [Real.sqrt_mul hℓ, mul_comm (√ℓ), mul_assoc]
    _ ≤ p * √Z * √ℓ := mul_le_mul_of_nonneg_right hbal (Real.sqrt_nonneg _)
    _ = p * √(Z * ℓ) := by rw [Real.sqrt_mul hZ, mul_assoc]

/-- Averaged payment. Here `q` is the law of the other rows, `r` and `p`
are the auxiliary and original row laws, and `f` can be a conditional event
probability. The overlap estimate `hrow` is needed only on the support of `q`. -/
theorem cofactor_payment_average {I : Type*} [Fintype I] (q : Ω → ℝ) (a : Ω → ι → ℝ)
    (x : I → ι → ℝ) (r p : I → ℝ) (f : Ω → I → ℝ) {Z K : ℝ}
    (hq : ∀ b, 0 ≤ q b) (hqsum : ∑ b, q b = 1) (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ b i, 0 ≤ f b i) (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hbal : ∀ i, r i * √(∑ b, q b * (x i ⬝ᵥ a b) ^ 2) ≤ p i * √Z)
    (hrow : ∀ b, 0 < q b → ∑ i, p i * |x i ⬝ᵥ a b| * f b i ≤ K) :
    ∑ b, q b * ∑ i, r i * (x i ⬝ᵥ a b) ^ 2 * f b i ≤ √(Z * Fintype.card ι) * K := by
  obtain ⟨ℓ, hℓ, hcost, hlev⟩ := exists_cofactorLeverage q a hq
  calc
    _ ≤ ∑ b, q b * (√(Z * ℓ b) * K) := by
      refine sum_le_sum fun b _ => ?_
      rcases (hq b).eq_or_lt with hb | hb
      · simp [← hb]
      apply mul_le_mul_of_nonneg_left _ hb.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow b hb) (Real.sqrt_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h := cofactor_payment (hr i) hZ (hℓ b) (hbal i) (hlev (x i) b hb)
      rw [← sq_abs, pow_two, ← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (abs_nonneg _)) (hf b i))
      exact le_of_eq (by ring)
    _ = √Z * (∑ b, q b * √(ℓ b)) * K := by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Real.sqrt_mul hZ]
      ring
    _ ≤ √(Z * Fintype.card ι) * K := by
      rw [Real.sqrt_mul hZ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sqrt_leverage_average hq hqsum hℓ hcost) (Real.sqrt_nonneg _)) hK

end PachSelection
