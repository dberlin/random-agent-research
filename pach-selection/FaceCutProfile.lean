module

public import FaceCutMoments

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.ChiThree
open Real Set MeasureTheory Spherical Filter Needle
open scoped Topology

def rate (a t : ℝ) := (√(2*π))⁻¹ * cubic (1+a^2) t

def profile (a : ℝ) := ∫ t in Ioi (0:ℝ), shell t*success (a*t)

lemma rate_eq (a t : ℝ) : rate a t = shell t*(normal (a*t)*t) := by
  rw [rate,shell,cubic,normal_eq,bell,bell,
    show -((1+a^2)/2)*t^2 = -(1/2)*t^2+(-(a*t)^2/2) by ring,exp_add]
  ring

lemma rate_deriv (a t : ℝ) : HasDerivAt (fun b => shell t*success (b*t)) (rate a t) a := by
  rw [rate_eq]
  have h := ((cdf_deriv (a*t)).comp a ((hasDerivAt_id' a).mul_const t)).const_mul (shell t)
  rw [one_mul] at h
  exact h

lemma rate_bound (a : ℝ) {t : ℝ} (ht : 0 < t) : ‖rate a t‖ ≤ rate 0 t := by
  have hp : 0 ≤ rate a t := by unfold rate cubic bell; positivity
  rw [norm_of_nonneg hp]
  unfold rate cubic bell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by nlinarith only [sq_nonneg (a*t)])

lemma profile_int (a : ℝ) : Integrable (fun t => shell t*success (a*t)) volume := by
  refine shell_int.mul_bdd (cdf_cont.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    (c := 1) (.of_forall fun t => ?_)
  rw [norm_of_nonneg (success_pos _).le]
  exact cdf_le _

lemma profile_deriv (a : ℝ) : HasDerivAt profile (total*skew' a) a := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hr (b : ℝ) : Integrable (rate b) μ :=
    ((cubic_int (show 0 < 1+b^2 by positivity)).const_mul _).restrict
  have hb : ∀ᵐ t ∂μ, ∀ b ∈ (univ : Set ℝ), ‖rate b t‖ ≤ rate 0 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun b _ => rate_bound b ht
  have he : (∫ t, rate a t ∂μ) = total*skew' a := by
    unfold rate μ skew'
    rw [integral_const_mul,cubic_total (by positivity),normal_total]
    field_simp
  rw [← he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : univ ∈ 𝓝 a)
    (F := fun b t => shell t*success (b*t)) (F' := rate)
    (.of_forall fun b => (profile_int b).restrict.aestronglyMeasurable)
    (profile_int a).restrict (hr a).aestronglyMeasurable hb (hr 0)
    (.of_forall fun t b _ => rate_deriv b t)).2

theorem profile_eq (a : ℝ) : profile a = total*(1/2+skew a) := by
  let g := fun x => profile x-total*(1/2+skew x)
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    have h := (profile_deriv x).sub (((skew_deriv x).const_add (1/2)).const_mul total)
    rw [sub_self] at h
    exact h
  have he : g 0 = g a := by
    apply is_const_of_deriv_eq_zero
    · exact fun x => (hg x).differentiableAt
    exact fun x => (hg x).deriv
  have hx : profile 0 = total*(1/2) := by
    simp only [profile,zero_mul,success_zero,integral_mul_const,shell_total]
  unfold g at he
  rw [hx,skew_zero] at he
  linarith only [he]

end PachSelection.Orthant.ChiThree
