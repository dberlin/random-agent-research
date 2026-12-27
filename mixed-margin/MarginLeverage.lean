module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace MixedMargin.Leverage

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def scale (w : ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i => w i * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' r x := by ext i; exact mul_left_comm (w i) r (x i)

variable (U : Submodule ℝ (EuclideanSpace ℝ ι)) (w : ι → ℝ)

noncomputable def image := U.map (scale w)

noncomputable def p (i : ι) : ℝ :=
  ‖(image U w).orthogonalProjectionOnto (EuclideanSpace.basisFun ι ℝ i)‖ ^ 2

theorem p_nonneg (i : ι) : 0 ≤ p U w i := sq_nonneg _

private theorem coord (V : Submodule ℝ (EuclideanSpace ℝ ι)) (y : V) (i : ι) :
    inner ℝ y (V.orthogonalProjectionOnto (EuclideanSpace.basisFun ι ℝ i)) = y.val i := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm,
    EuclideanSpace.basisFun_inner]

private theorem norm_scale (x : EuclideanSpace ℝ ι) :
    ‖scale w x‖ ^ 2 = ∑ j, (w j * x j) ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rfl

theorem sq_le_p_mul (x : U) (i : ι) :
    (w i * x.val i) ^ 2 ≤ p U w i * ∑ j, (w j * x.val j) ^ 2 := by
  let y : image U w := ⟨scale w x.val, x.val, x.property, rfl⟩
  have h := real_inner_mul_inner_self_le y
    ((image U w).orthogonalProjectionOnto (EuclideanSpace.basisFun ι ℝ i))
  rw [coord, ← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_comm] at h
  rw [← norm_scale]
  exact h

theorem p_le (i : ι) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : U, (w i * x.val i) ^ 2 ≤ c * ∑ j, (w j * x.val j) ^ 2) :
    p U w i ≤ c := by
  rcases (p_nonneg U w i).eq_or_lt with he | hp
  · exact he ▸ hc
  let y := (image U w).orthogonalProjectionOnto (EuclideanSpace.basisFun ι ℝ i)
  obtain ⟨x, hx, hxy⟩ := y.property
  have hy : y.val i = p U w i := (coord _ y i).symm.trans (real_inner_self_eq_norm_sq y)
  have hh : (scale w x i) ^ 2 ≤ c * ‖scale w x‖ ^ 2 := by
    rw [norm_scale]
    exact h ⟨x, hx⟩
  rw [hxy, hy, sq, Submodule.norm_coe] at hh
  exact le_of_mul_le_mul_right hh hp

theorem sum_p_eq_finrank : ∑ i, p U w i = (Module.finrank ℝ (image U w) : ℝ) := by
  let b := stdOrthonormalBasis ℝ (image U w)
  unfold p
  simp_rw [← b.sum_sq_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [sum_comm]
  simp_rw [(EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left, Submodule.norm_coe,
    b.orthonormal.norm_eq_one]
  simp

theorem sum_p_le_finrank : ∑ i, p U w i ≤ (Module.finrank ℝ U : ℝ) := by
  rw [sum_p_eq_finrank]
  exact_mod_cast Submodule.finrank_map_le (scale w) U

theorem sum_p_one_le : ∑ i, p U 1 i ≤ (Module.finrank ℝ U : ℝ) := sum_p_le_finrank U 1

omit [Fintype ι] in
theorem image_mul (t : ι → ℝ) : image U (fun i => t i * w i) = image (image U w) t := by
  have h : scale (fun i => t i * w i) = (scale t).comp (scale w) := by
    ext x i
    exact mul_assoc (t i) (w i) (x i)
  unfold image
  rw [h, Submodule.map_comp]

theorem sum_p_mul_le (t : ι → ℝ) : ∑ i, p U (fun i => t i * w i) i ≤ ∑ i, p U w i := by
  rw [sum_p_eq_finrank, image_mul, sum_p_eq_finrank]
  exact_mod_cast Submodule.finrank_map_le (scale t) (image U w)

end MixedMargin.Leverage
