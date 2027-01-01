module

public import PromiseSuffixComplex

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Filter Asymptotics Bornology
open scoped Classical Topology Filter

lemma bounded_right {f : ℂ → ℂ} (df : Differentiable ℂ f) {C : ℝ}
    (bounded : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C)
    (boundary : ∀ x : ℝ, ‖f (x * Complex.I)‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) : ‖f z‖ ≤ 1 := by
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real df.diffContOnCl
    ⟨1,by norm_num,0,?_⟩ ⟨C,?_⟩ boundary hz
  · refine Asymptotics.IsBigO.of_bound C (eventually_inf_principal.mpr ?_)
    filter_upwards with x hx
    simpa only [zero_mul,Real.exp_zero,norm_one,mul_one] using bounded x (le_of_lt hx)
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact bounded x (by simpa using hx)

variable {ι : Type} {rule : Finset ι → ℕ → Prop} {p : (ι → ℝ) → ℝ}
  {F : (ι → ℂ) → ℂ} {L : ℝ}

/-- There is no dependence on the coefficient norm. In particular the
imaginary-coordinate budget is a maximum and not a sum. -/
theorem sharp_type (h : AnalyticTest rule p L F) (unit : ∀ x, |p x| ≤ 1)
    (z : ι → ℂ) {M : ℝ} (hm : 0 ≤ M) (hz : ∀ i, |(z i).im| ≤ M) :
    ‖F z‖ ≤ Real.exp (L*M) := by
  let X := fun i (w : ℂ) => ((z i).re:ℂ) + ((z i).im:ℂ)*(w*Complex.I)
  let A := fun w => F (fun i => X i w)
  let f := fun w => A w * Complex.exp (-((L*M:ℝ):ℂ)*w)
  obtain ⟨C,_,growth⟩ := h.bound
  have dif : Differentiable ℂ A := fun w => (h.analytic (a:=w) X (by intro; unfold X; fun_prop)).differentiableAt
  have df : Differentiable ℂ f := by unfold f; fun_prop
  have norm (w : ℂ) : ‖f w‖ = ‖A w‖ / Real.exp (L*M*w.re) := by
    unfold f
    rw [norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,
      Complex.re_ofReal_mul,Real.exp_neg,div_eq_mul_inv]
  have bounded (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ C := by
    rw [norm,div_le_iff₀ (Real.exp_pos _),mul_assoc L]
    apply growth _ _ (mul_nonneg hm hw)
    intro i
    simp only [X,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,Complex.mul_I_im,
      abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hz i) hw
  have boundary (x : ℝ) : ‖f (x*Complex.I)‖ ≤ 1 := by
    let y := fun i => (z i).re - (z i).im*x
    have eq : (fun i => X i (x*Complex.I)) = fun i => (y i:ℂ) := by
      funext i
      simp [X,y,mul_assoc,sub_eq_add_neg]
    rw [norm,Complex.mul_I_re,Complex.ofReal_im,neg_zero,mul_zero,Real.exp_zero,div_one]
    unfold A
    rw [eq,h.trace,Complex.norm_real,Real.norm_eq_abs]
    exact unit _
  have base : (fun i => X i 1) = z := by
    funext i
    simp only [X,one_mul,Complex.re_add_im]
  have result := bounded_right df bounded boundary (z:=1) (by simp)
  rw [norm,Complex.one_re,mul_one,div_le_iff₀ (Real.exp_pos _),one_mul] at result
  unfold A at result
  rwa [base] at result

end PartialComposition.Suffix
