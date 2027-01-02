module

public import AngularMean
public import FrameProbability
public import SignedSurvival

@[expose] public section

/-! # Spherical chamber centroid and coordinate products

The centroid is tested against its own direction in the angular law.
For the product estimate, a one-sided dilation tangent for the first
radial moment gives the needed square bound using only two moments. -/

noncomputable section
namespace SphericalCovering.SignedCentroid
open Module MeasureTheory Filter FrameBudget FrameProbability AngularLoss
open Set (Ici indicator)
open Finset (univ sum_congr sum_mul)
open scoped RealInnerProductSpace Topology

variable {n : ℕ}

private lemma dilate {f : (Fin n → ℝ) → ℝ} (hi : Integrable f (orthant (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => f (r • x)) (orthant (Fin n)) ∧
    r^n * (∫ x, f (r • x) ∂orthant (Fin n)) = ∫ x, f x ∂orthant (Fin n) := by
  let s := Ici (0 : Fin n → ℝ)
  have hs : MeasurableSet s := measurableSet_Ici
  have he : (fun x => s.indicator f (r • x)) = s.indicator (fun x => f (r • x)) := by
    funext x
    have hiff : r • x ∈ s ↔ x ∈ s :=
      ⟨fun h i => nonneg_of_mul_nonneg_right (h i) hr,fun h i => mul_nonneg hr.le (h i)⟩
    simp only [indicator,hiff]
  constructor
  · apply (integrable_indicator_iff hs).mp
    rw [← he]
    exact ((integrable_indicator_iff hs).mpr hi).comp_smul hr.ne'
  have h := Measure.integral_comp_smul_of_nonneg volume (s.indicator f) r (hR := hr.le)
  rw [he,integral_indicator hs,integral_indicator hs,finrank_pi,Fintype.card_fin,smul_eq_mul] at h
  exact (congrArg (r^n * ·) h).trans (mul_inv_cancel_left₀ (pow_ne_zero n hr.ne') _)

private lemma contact {A : ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → r^(n+1)*(A+((1-r^2)*n/2)*(2-A)) ≤ A) :
    2*(n:ℝ) ≤ (2*n+1)*A := by
  let f := fun r : ℝ => r^(n+1)*(A+((1-r^2)*n/2)*(2-A))
  have hd : HasDerivAt f ((2*n+1)*A-2*n) 1 := by
    have hc := ((((hasDerivAt_id' (1:ℝ)).fun_pow 2).const_sub 1).mul_const (n:ℝ)).div_const 2
    refine (((hasDerivAt_id' (1:ℝ)).fun_pow (n+1)).mul
      ((hc.mul_const (2-A)).const_add A)).congr_deriv ?_
    norm_num
    ring
  rw [← sub_nonneg]
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hp
  have hr' : r < 1 := hr
  rw [slope_def_field,show f 1 = A by simp [f]]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h r hp hr')) (sub_nonpos.mpr hr'.le)

/-- A sharpened lower bound `2n/(2n+1)` for the mean normalized radius.
For inward dilations the cubic tangent term can be minorized by `2R²-R`. -/
theorem radial_lower (hn : 0 < (n:ℝ)) : 2*(n:ℝ) ≤ (2*n+1)*radialScale n := by
  have hm : Signed (gram (0 : Operator (Fin n)) 1 0) 1 := regular_signed zero_le_one (by simp)
  let R := radialFactor (0 : Operator (Fin n)) 1 0 1
  let ρ := AngularLoss.density (gram (0 : Operator (Fin n)) 1 0) 1
  let f := fun x => R x*ρ x
  let g := fun x => R x^2*ρ x
  have hl := density_law hm (gram_continuous _ _ _) zero_lt_one (by simpa using hn) 0
  have hr2 (x : Fin n → ℝ) : R x^2 = gramQuadratic 0 1 0 x/n := by
    have h := hm x
    rw [Fintype.card_fin] at h
    have hp : 0 ≤ gramQuadratic 0 1 0 x := nonneg_of_mul_nonneg_right
      ((mul_nonneg zero_le_one (sq_nonneg _)).trans h) hn
    unfold R radialFactor
    rw [mul_one,Real.sq_sqrt (div_nonneg hp hn.le)]
  obtain ⟨hi,hv⟩ := radialFactor_mean hm hn zero_lt_one
  obtain ⟨hi₂,hv₂⟩ := orthant_radial_moment hm hn zero_lt_one (F := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
    (by simpa only [one_mul] using hl.finite)
  simp only [one_mul,hl.prob,mul_one] at hi₂ hv₂
  have hg : Integrable g (orthant (Fin n)) := by
    simp only [g,hr2,div_mul_eq_mul_div]
    exact hi₂.div_const _
  have he : (∫ x, g x ∂orthant (Fin n)) = 1 := by
    simp only [g,hr2,div_mul_eq_mul_div,integral_div,ρ,hv₂,div_self hn.ne']
  apply contact
  intro r hr hr'
  let c := (1-r^2)*n/2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by nlinarith) hn.le) (by norm_num)
  have ht (x : Fin n → ℝ) : r*(f x+c*(2*g x-f x)) ≤ f (r • x) := by
    have hd : ρ (r • x) = Real.exp (c*R x^2)*ρ x := by
      change Real.exp (-gramQuadratic 0 1 0 (r • x) / (2*1)) / _ =
        Real.exp _ * (Real.exp (-gramQuadratic 0 1 0 x / (2*1)) / _)
      rw [← mul_div_assoc,← Real.exp_add,gramQuadratic_smul,hr2]
      congr 2
      unfold c
      field_simp
      ring
    have hR : R (r • x) = r*R x := by
      unfold R radialFactor
      rw [gramQuadratic_smul,mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
    have h0 : 0 ≤ R x*ρ x := mul_nonneg (Real.sqrt_nonneg _) (hl.pos x).le
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*R x^2)) h0
    have h2 := mul_nonneg (mul_nonneg hc (sq_nonneg (R x-1))) h0
    unfold f g
    rw [hd,hR,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [h1,h2]
  obtain ⟨hi',he'⟩ := dilate (f := f) hi hr
  have hsub : Integrable (fun x => 2*g x-f x) (orthant (Fin n)) := (hg.const_mul 2).sub hi
  have hadd := hi.add (hsub.const_mul c)
  have hh := integral_mono (hadd.const_mul r) hi' ht
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hi (hsub.const_mul c),integral_const_mul] at hh
  change Integrable f (orthant (Fin n)) at hi
  rw [integral_sub (hg.const_mul 2) hi,integral_const_mul,he,mul_one] at hh
  change (∫ x, f x ∂orthant (Fin n)) = radialScale n at hv
  rw [pow_succ,mul_assoc,← hv]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le n)).trans_eq he'

theorem radialScale_sq (hn : 0 < (n:ℝ)) : ((n:ℝ)-1)/n ≤ radialScale n ^ 2 := by
  have h := radial_lower hn
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [div_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left hs hn.le,hn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : Chamber (Fin n) E} {B : Basis (Fin n) ℝ E}

/-- Mean coefficient vector of the sphere of radius `√n` in the chamber. -/
def chamberL (B : Basis (Fin n) ℝ E) := angularMean (chamberDeformation B 0 0) 0 0 1

lemma centroid_eq (hc : c.v = ⇑B) (l : Fin n → ℝ) : centroid c l = B.equivFun.symm l := by
  rw [centroid,hc,Basis.equivFun_symm_apply]

lemma axialMean_eq (hc : c.v = ⇑B) (l : Fin n → ℝ) (i : Fin n) :
    axialMean c l i = SignedSurvival.matrix B l i := by
  rw [axialMean,centroid_eq hc,hc,SignedSurvival.matrix,chamber_gram]

lemma mean_eq (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ)) :
    SignedSurvival.mean B 1 = radialScale n • chamberL B := by
  funext i
  rw [SignedSurvival.mean,SignedSurvival.matrix]
  simp_rw [mul_comm _ (AngularLoss.density _ _ _)]
  exact (angularW_coordinate_mean (D := chamberDeformation B 0 0) (d := 0) (a := 0)
    hs hn zero_lt_one i).2

theorem chamber_product (hc : c.v = ⇑B) (hs : Signed (SignedSurvival.matrix B) 1)
    (hn : 1 < (n:ℝ)) (i : Fin n) :
    axialMean c (chamberL B) i * chamberL B i ≤ (n:ℝ)/(n-1) := by
  have hn' : 0 < (n:ℝ) := by linarith
  rw [axialMean_eq hc]
  exact SignedSurvival.chamber_product hs (mean_eq hs hn') hn (radialScale_sq hn') i

/-- Testing the angular vectors against their mean avoids any completeness
assumption on the ambient space and uses only scalar integrals. -/
theorem centroid_norm (hc : c.v = ⇑B) (hs : Signed (SignedSurvival.matrix B) 1)
    (hn : 0 < (n:ℝ)) : ‖centroid c (chamberL B)‖^2 ≤ n := by
  let D := chamberDeformation B 0 0
  let ρ := AngularLoss.density (gram D 0 0) 1
  let W := angularW D 0 0 1
  let m := centroid c (chamberL B)
  have hm : Signed (gram D 0 0) 1 := hs
  have hl := density_law hm (gram_continuous _ _ _) zero_lt_one (by simpa using hn) D
  have hi (i : Fin n) : Integrable (fun w => W w i * ρ w) (orthant (Fin n)) := by
    have h := (angularW_first_moment hm hn zero_lt_one (H := fun x => |x i|)
      (continuous_apply i).abs (fun _ => abs_nonneg _) (by
        intro r hr x; rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr])).1
    apply h.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have hp : 0 ≤ W w i := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hw i)
    change |W w i| * ρ w = W w i*ρ w
    rw [abs_of_nonneg hp]
  let f := fun (i : Fin n) w => axialMean c (chamberL B) i * (W w i * ρ w)
  have hf (i : Fin n) (_ : i ∈ univ) : Integrable (f i) (orthant (Fin n)) := (hi i).const_mul _
  have he : (∫ w, ∑ i, f i w ∂orthant (Fin n)) = ‖m‖^2 := by
    rw [integral_finsetSum univ hf,← mean_product c (chamberL B)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  have hb : ∀ᵐ w ∂orthant (Fin n), 2*(∑ i, f i w) ≤ ((n:ℝ)+‖m‖^2)*ρ w := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have hq : gramQuadratic D 0 0 (W w) ≤ n := by
      by_cases hz : w = 0
      · simp [hz,W,angularW,gramQuadratic]
      simpa only [mul_one] using (angularW_quadratic hm hn zero_lt_one hw hz).le
    have hnorm : ‖centroid c (W w)‖^2 ≤ n := by
      rw [← mean_product]
      simpa only [axialMean_eq hc,mul_comm,gramQuadratic,SignedSurvival.matrix,D] using hq
    have hdot : (∑ i, f i w) = ⟪centroid c (W w),m⟫ * ρ w := by
      rw [centroid,sum_inner,sum_mul]
      exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; unfold f axialMean m; ring
    have h0 := sq_nonneg ‖centroid c (W w)-m‖
    rw [norm_sub_sq_real] at h0
    rw [hdot,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hnorm,h0]) (hl.pos w).le
  have hsum := integrable_finsetSum univ hf
  have h := integral_mono_ae (hsum.const_mul 2) (hl.finite.const_mul ((n:ℝ)+‖m‖^2)) hb
  rw [integral_const_mul,integral_const_mul,hl.prob,he] at h
  change ‖m‖^2 ≤ n
  linarith only [h]

end SphericalCovering.SignedCentroid
