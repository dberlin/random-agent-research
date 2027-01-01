module

public import FaceCutSlices
public import FaceCutProfile

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open ApexSection PolarComparison MeasureTheory Set Real ChiThree
open scoped RealInnerProductSpace Pointwise
variable {z : Space} {e : Frame z} {L : Change 2} {C : Cone 2}

lemma radius_ge (y : Plane) : 1 ≤ radius y := by
  apply Real.le_sqrt_of_sq_le; nlinarith only [sq_nonneg ‖y‖]

lemma scale_radial {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), t^2*bell (r^2) t*g (r*t)) =
    (r⁻¹)^3*(∫ t in Ioi (0:ℝ), shell t*g t) := by
  have hs : r • Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext t; constructor
    · rintro ⟨s,hs,rfl⟩; exact mul_pos hr hs
    intro ht; exact ⟨t/r,div_pos ht hr,mul_div_cancel₀ _ hr.ne'⟩
  have he := Measure.setIntegral_comp_smul_of_pos volume (fun x => shell x*g x) (Ioi (0:ℝ)) hr
  simp only [hs,smul_eq_mul,Module.finrank_self,pow_one] at he
  have hh (t : ℝ) : t^2*bell (r^2) t*g (r*t) = (r⁻¹)^2*(shell (r*t)*g (r*t)) := by
    unfold shell bell
    rw [show -(1/2)*(r*t)^2 = -(r^2/2)*t^2 by ring]
    field_simp
  simp_rw [hh]
  rw [integral_const_mul,he]; ring

lemma shell_envelope (h : PolarComparison.Chart C e L) (K : ℝ) (f : Space → ℝ)
    (hf : Measurable f) (hb : ∀ u, ‖f u‖ ≤ K) :
    Integrable (fun p : ℝ × Plane => p.1^2*(exp (-(‖p.1 • tip e p.2‖^2)/2)*f (p.1 • tip e p.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (simplex (shape L)))) := by
  have he : Continuous (tip e) := continuous_const.add (continuous_subtype_val.comp e.continuous)
  have hc : Continuous (fun p : ℝ × Plane => p.1 • tip e p.2) := continuous_fst.smul (he.comp continuous_snd)
  have hm : volume (simplex (shape L)) ≠ ⊤ := (shape_compact L).measure_lt_top.ne
  have hk : IntegrableOn (fun _ : Plane => K) (simplex (shape L)) volume := integrableOn_const hm
  have hg : IntegrableOn shell (Ioi (0:ℝ)) volume := shell_int.integrableOn
  refine (hg.mul_prod hk).mono' ?_ (.of_forall fun p => ?_)
  · exact (((measurable_fst.pow_const 2).mul ((by fun_prop :
      Measurable (fun p : ℝ × Plane => exp (-(‖p.1 • tip e p.2‖^2)/2))).mul
      (hf.comp hc.measurable)))).aestronglyMeasurable
  rw [norm_mul,norm_mul,norm_of_nonneg (sq_nonneg _),norm_of_nonneg (exp_pos _).le,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,tip_norm _ h.unit]
  have hx : exp (-(p.1^2*radius p.2^2)/2) ≤ bell 1 p.1 := by
    refine exp_le_exp.mpr ?_
    have hy := mul_le_mul_of_nonneg_left (one_le_pow₀ (radius_ge p.2) (n := 2)) (sq_nonneg p.1)
    linarith only [hy]
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (hb _) (norm_nonneg _)
    (mul_nonneg (sq_nonneg _) (bell_pos _ _).le)

lemma observable (h : PolarComparison.Chart C e L) (f : Space → ℝ)
    (hf : Measurable f) {K : ℝ} (hb : ∀ u, ‖f u‖ ≤ K)
    (hi : Integrable ((C : Set Space).indicator (fun x => exp (-(‖x‖^2)/2)*f x)) volume) :
    (∫ x, (C : Set Space).indicator (fun u => exp (-(‖u‖^2)/2)*f u) x) =
      ∫ y in simplex (shape L), weight y*(∫ t in Ioi (0:ℝ), shell t*f ((t/radius y) • tip e y)) := by
  rw [cone_slices h hi,integral_integral_swap (shell_envelope h K f hf hb)]
  apply setIntegral_congr_fun (shape_compact L).measurableSet
  intro y _
  have hr := zero_lt_one.trans_le (radius_ge y)
  dsimp only
  rw [weight,← scale_radial hr (fun t => f ((t/radius y) • tip e y))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,tip_norm _ h.unit,bell,
    mul_div_cancel_left₀ _ hr.ne',show -(t^2*radius y^2)/2 = -(radius y^2/2)*t^2 by ring,mul_assoc]

end PachSelection.Orthant.Localization
