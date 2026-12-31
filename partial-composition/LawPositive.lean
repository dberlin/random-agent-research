module

public import LawFatou

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory Filter Topology
open scoped FourierTransform Real RealInnerProductSpace

private def smooth (c x : ℝ) := Real.exp (-c⁻¹*x^2)

private lemma damp {h : ℝ → ℂ} (hi : Integrable h) {k : ℝ → ℝ}
    (eq : ∀ x, 𝓕 h x = (k x : ℂ)) {c : ℝ} (hc : 0 < c) :
    ((∫ x, smooth c x*k x : ℝ) : ℂ) =
      ∫ w : ℝ, (((π : ℂ)*c) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-π ^ 2 * c * ‖(0:ℝ)-w‖ ^ 2)) • h w := by
  let u (x : ℝ) : ℂ := smooth c x
  have hu : Integrable u := (integrable_exp_neg_mul_sq (inv_pos.mpr hc)).ofReal
  have form : u = fun x : ℝ => Complex.exp (-(c : ℂ)⁻¹ * ‖x‖ ^ 2) := by
    funext x
    simp [u,smooth,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs]
  have flip : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm x y
  have aux := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hu hi
  rw [flip] at aux
  change (∫ x, 𝓕 u x • h x) = ∫ x, u x • 𝓕 h x at aux
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul,← eq]
  refine aux.symm.trans ?_
  rw [form]
  apply integral_congr_ae
  filter_upwards with x
  rw [fourier_gaussian_innerProductSpace (show 0 < ((c : ℂ)⁻¹).re by simpa using inv_pos.mpr hc),
    div_inv_eq_mul,div_inv_eq_mul,zero_sub,norm_neg]
  ring_nf

/-- A continuous integrable autocorrelation with nonnegative transform
    already has integrable spectrum. Gaussian damping avoids needing
    any pointwise decay estimate on the truncated cosine transform. -/
lemma integrable_spectrum {h : ℝ → ℂ} (hi : Integrable h) (hc : Continuous h)
    {k : ℝ → ℝ} (hk : Continuous k) (nn : ∀ x, 0 ≤ k x)
    (eq : ∀ x, 𝓕 h x = (k x : ℂ)) : Integrable k := by
  have lim : Tendsto (fun c : ℝ => ((∫ x, smooth c x*k x : ℝ) : ℂ)) atTop (𝓝 (h 0)) := by
    apply (Real.tendsto_integral_gaussian_smul' hi (hc.continuousAt (x := 0))).congr'
    filter_upwards [eventually_gt_atTop 0] with c hpos using (damp hi eq hpos).symm
  let a (n : ℕ) : ℝ := n+1
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop
  have pos (n) : 0 < a n := by unfold a; positivity
  let F (n : ℕ) (x : ℝ) := smooth (a n) x*k x
  have hF (n) : Integrable (F n) := by
    have g : Integrable (smooth (a n)) := integrable_exp_neg_mul_sq (inv_pos.mpr (pos n))
    refine (g.mul_const (∫ v, ‖h v‖)).mono' (g.1.mul hk.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have le := Real.norm_fourier_le_integral_norm h x
    rw [eq,Complex.norm_real] at le
    rw [show F n x = smooth (a n) x*k x from rfl,norm_mul,
      Real.norm_of_nonneg (show 0 ≤ smooth (a n) x from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
  have point (x) : Tendsto (fun n => F n x) atTop (𝓝 (k x)) := by
    have base := ((tendsto_inv_atTop_zero.comp ha).neg.mul_const (x^2)).rexp.mul_const (k x)
    simpa only [F,smooth,Function.comp_apply,neg_zero,zero_mul,Real.exp_zero,one_mul] using base
  have bound : ∀ᶠ n in atTop, (∫ x, F n x) ≤ ‖h 0‖+1 := by
    filter_upwards [(lim.comp ha).norm.eventually (gt_mem_nhds (lt_add_one ‖h 0‖))] with n hle
    change ‖((∫ x, F n x : ℝ) : ℂ)‖ < _ at hle
    rw [Complex.norm_real,Real.norm_eq_abs] at hle
    exact (le_abs_self _).trans hle.le
  exact (pass (by positivity) hF (fun n x => mul_nonneg (Real.exp_pos _).le (nn x)) point bound).1

end PartialComposition.ProductLaw.Cosine
