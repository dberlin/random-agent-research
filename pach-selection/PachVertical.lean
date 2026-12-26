module
public import Mathlib
@[expose] public section
namespace PachSelection
open Polynomial Filter Topology
noncomputable def verticalDiff (p : Polynomial ℂ) (t : ℝ) : ℂ :=
  (((1 : ℂ) + (t : ℂ)^2) * p.eval (2 * (t : ℂ) * Complex.I) -
    p.eval ((t : ℂ) * Complex.I)) / ((t : ℂ) * Complex.I)

private theorem vertical_eval_le (p : Polynomial ℂ)
    (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖p.eval ((t : ℂ) * Complex.I)‖ ≤ ‖p.eval (2 * (t : ℂ) * Complex.I)‖ := by
  have hroots : ∀ a ∈ p.roots, a.im ≤ 0 := fun a ha =>
    le_of_not_gt fun h => hp a h (isRoot_of_mem_roots ha)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots,
    norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  generalize p.roots = s at hroots ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hroots a (by simp)
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    refine mul_le_mul ?_ (ih fun b hb => hroots b (by simp [hb])) (norm_nonneg _) (norm_nonneg _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le ha]

theorem verticalDiff_ne_zero (p : Polynomial ℂ)
    (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) {t : ℝ} (ht : 0 < t) :
    verticalDiff p t ≠ 0 := by
  have hpos : 0 < ‖p.eval ((t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (hp _ (by simpa using ht))
  have hle := vertical_eval_le p hp ht
  have hscale : 1 < ‖(1 : ℂ) + (t : ℂ)^2‖ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact lt_add_of_pos_right _ (sq_pos_of_pos ht)
  apply div_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero)
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  rw [norm_mul]
  exact (hle.trans_lt (lt_mul_of_one_lt_left (hpos.trans_le hle) hscale)).ne'

theorem tendsto_verticalDiff (p : Polynomial ℂ) :
    Tendsto (verticalDiff p) (𝓝[>] (0 : ℝ)) (𝓝 (p.coeff 1)) := by
  let f (t : ℝ) := 2 * p.divX.eval (2 * (t : ℂ) * Complex.I) -
    p.divX.eval ((t : ℂ) * Complex.I) +
    (t : ℂ) / Complex.I * p.eval (2 * (t : ℂ) * Complex.I)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hzero : f 0 = p.coeff 1 := by
    simp [f, two_mul]
    rw [← coeff_zero_eq_eval_zero, coeff_divX]
  rw [← hzero]
  apply (hf.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
  have heval (z : ℂ) : p.eval z = p.divX.eval z * z + p.coeff 0 := by
    simpa only [eval_add, eval_mul, eval_X, eval_C] using
      congrArg (eval z) p.divX_mul_X_add.symm
  unfold f verticalDiff
  rw [heval (2 * (t : ℂ) * Complex.I), heval ((t : ℂ) * Complex.I)]
  field_simp [Complex.I_ne_zero]
  ring

end PachSelection
