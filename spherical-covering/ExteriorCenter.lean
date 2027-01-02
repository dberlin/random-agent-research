module

public import Exterior
public import ExteriorMoments

@[expose] public section

namespace SphericalCovering.AngularLoss.Exterior
open Finset Real MeasureTheory ConeTransfer
open scoped Classical
noncomputable section

variable {n : ℕ} {K c t z : ℝ} {s : Strip}
local notation "d₀" => regularD n K
local notation "a₀" => regularA n K
local notation "D₀" => (0 : Operator (Fin n))

/-- Regular exit abscissa in the scaled ray coordinate. -/
def axis (n : ℕ) (K T : ℝ) := n * regularA n K / √K * T

/-- At the reference exit the abscissa is the tangent root parameter. -/
def reference (n : ℕ) (K t : ℝ) := √K * t / (n * regularA n K)

lemma axis_reference (hs : s.Covers n K) (t : ℝ) : axis n K (reference n K t) = t := by
  obtain ⟨hn,hk,_⟩ := hs.bounds
  have hn' : 0 < (n : ℝ) := by linarith
  have hk' : 0 < K := by linarith
  have ha : 0 < a₀ := div_pos (by linarith) (by linarith)
  unfold axis reference
  field_simp

lemma axis_band (hs : s.Covers n K) {T : ℝ} (hT : T ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ axis n K T ∧ axis n K T ∈ SignedTangent.band n := by
  obtain ⟨hn,hk,hkn,hd,_,ha,_,he,_⟩ := hs.bounds
  have hn' : 0 < (n : ℝ) := by linarith
  have hk' : 0 < K := by linarith
  have h₁ := hT.1
  have h₂ : 0 ≤ axis n K T := by unfold axis; positivity
  refine ⟨h₂, (neg_neg_of_pos (sqrt_pos.mpr hn')).trans_le h₂, ?_⟩
  have h₃ : (n:ℝ)*a₀/√K ≤ √K := by
    rw [div_le_iff₀ (sqrt_pos.mpr hk'),mul_self_sqrt hk'.le]
    linarith
  exact lt_of_le_of_lt ((mul_le_of_le_one_right (by positivity) hT.2).trans h₃)
    (sqrt_lt_sqrt hk'.le hkn)

/-- The one-dimensional correction in (C1) when the deformation vanishes. -/
def diagonalCorrection (n : ℕ) (K T x : ℝ) (H : ℝ → ℝ) :=
  rayAverage n x fun y =>
    let S := rayS n K T x y
    (S - rayY n K x y) * H S

lemma integrable_ray (hn : 3 < (n:ℝ)) {x : ℝ} (hx : 0 ≤ x)
    (hband : x ∈ SignedTangent.band n) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => f (angularZ n x y, y * angularZ n x y) * angularKernel n x y)
      (Set.Ioi (0:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hμ := mass_pos_ray hn hband
  have hi : IntegrableOn (angularKernel n x) (Set.Ioi (0:ℝ)) := by
    by_contra h
    exact hμ.ne' (integral_undef h)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) √n)) :
    IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) √n)).bddAbove_image hf.abs.continuousOn
  have hz : Measurable (angularZ n x) := by unfold angularZ; fun_prop
  have hm : Measurable (fun y => f (angularZ n x y,y * angularZ n x y)) := by fun_prop
  refine (hi.norm.const_mul M).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  let v := 1 + (2*x*y+y^2)/(n:ℝ)
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  have hv' : 0 < √v := sqrt_pos.mpr (zero_lt_one.trans_le hv)
  have hz₁ : angularZ n x y ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hv)
  have hz₀ : 0 ≤ angularZ n x y := inv_nonneg.mpr (sqrt_nonneg _)
  have hz₂ : y * angularZ n x y ≤ √n := by
    change y * (√v)⁻¹ ≤ _
    rw [← div_eq_mul_inv,div_le_iff₀ hv']
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hn'.le,sq_sqrt (zero_le_one.trans hv)]
    unfold v
    rw [mul_add,mul_div_cancel₀ _ hn'.ne']
    linarith only [hn',mul_nonneg hx hy'.le]
  rw [norm_mul,Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_right (hM ⟨_,⟨⟨hz₀,hz₁⟩,mul_nonneg hy'.le hz₀,hz₂⟩,rfl⟩) (norm_nonneg _)

namespace Fields
variable (φ : Fields)

/-- The regular restriction of (C1) prescribes only F, not its derivatives. -/
def RegularF (n : ℕ) (K c : ℝ) : Prop := ∀ T ∈ Set.Icc (0:ℝ) 1,
  φ.F T = tangentValue n c (axis n K T) - diagonalCorrection n K T (axis n K T) φ.H

theorem diagonal (hs : s.Covers n K) (hf : φ.RegularF n K c) :
    ∀ T ∈ Set.Icc (0:ℝ) 1, φ.cost n K c T ((n*a₀/√K)*T) = 0 := by
  intro T hT
  let x := axis n K T
  obtain ⟨hx,hband⟩ := axis_band hs hT
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hμ : 0 < angularM n x := mass_pos_ray hn hband
  have hi : IntegrableOn (angularKernel n x) (Set.Ioi (0:ℝ)) := by
    by_contra h
    exact hμ.ne' (integral_undef h)
  let U := fun y => (rayS n K T x y - rayY n K x y) * φ.H (rayS n K T x y)
  have hu : IntegrableOn (fun y => U y * angularKernel n x y) (Set.Ioi (0:ℝ)) := by
    let f : ℝ × ℝ → ℝ := fun p =>
      let Y := √K*p.2
      let S := T*p.1+Y/n
      (S-Y)*φ.H S
    have hH := φ.hH
    simpa only [U,f,rayY,rayS,mul_assoc] using integrable_ray hn hx hband
      (show Continuous f by unfold f; fun_prop)
  have hV : rayV n K T x = 0 := by unfold rayV x axis; ring
  change φ.cost n K c T x = 0
  unfold cost
  simp only [hV,zero_mul,mul_zero,add_zero]
  change tangentValue n c x - rayAverage n x (fun y => U y + φ.F T) = 0
  have he : rayAverage n x (fun y => U y + φ.F T) = rayAverage n x U + φ.F T := by
    unfold rayAverage
    simp only [add_mul,integral_add hu (hi.const_mul (φ.F T)),integral_const_mul,add_div]
    rw [show (∫ y in Set.Ioi (0:ℝ), angularKernel n x y) = angularM n x from rfl,
      mul_div_cancel_right₀ _ hμ.ne']
  rw [he]
  change tangentValue n c x - (diagonalCorrection n K T x φ.H + φ.F T) = 0
  rw [hf T hT]
  unfold x
  ring

end Fields

/-- Dimension-free polynomial checks at a root. `γ` is a lower bound on
its normalized price, checked against the actual scalar integral. -/
structure RootSigns (s : Strip) (n : ℕ) (K c t γ : ℝ) : Prop where
  pos : 0 < c
  positive : 0 < γ
  price : γ * angularM n t ≤ c * (2 * angularM n 0) * angularG₀ n t
  lower : s.b.root^2 * K * centerM n t^2 ≤ 1
  upper : 1 ≤ (if s = .first then (0.90:ℝ) else 0.96)^2 * K * centerM n t^2
  beta : K * (s.b.beta * centerD n K t)^2 ≤ (γ * centerM n t)^2
  slope : -centerB n t ≤ s.b.slope * centerQ n t
  curvature : s.b.curvature * centerQ n t * centerD n K t ≤ -γ * K * centerB n t

variable {γ : ℝ}

lemma RootSigns.bounds (h : RootSigns s n K c t γ) (hs : s.Covers n K)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) :
    s.b.root ≤ tangentRoot n K t ∧
    tangentRoot n K t ≤ (if s = .first then (0.90:ℝ) else 0.96) ∧
    s.b.beta ≤ tangentBeta n K c t ∧ SignedTangent.slope n t ≤ s.b.slope ∧
    s.b.curvature ≤ tangentBeta n K c t * K * SignedTangent.slope n t * (K * tangentRoot n K t) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hγ : γ ≤ tangentValue n c t := by
    rw [tangentValue_eq hn ht, le_div_iff₀ (mass_pos_ray hn ht)]
    exact h.price
  obtain ⟨_,hq,hd,hl,hu,hβ⟩ := tangent_center_formulas hn hk ht ht₀ he c
  have hK := sqrt_pos.mpr hk
  rw [mul_assoc] at hl
  change _ = 1 / (√K * centerM n t) at hl
  have hm : 0 < centerM n t := by
    have hp : 0 < tangentRoot n K t := mul_pos hK (SignedTangent.L_pos hn ht)
    rw [hl] at hp
    exact pos_of_mul_pos_right (one_div_pos.mp hp) hK.le
  change 0 < centerQ n t at hq
  change 0 < centerD n K t at hd
  change _ = -centerB n t / centerQ n t at hu
  rw [mul_assoc (tangentValue n c t)] at hβ
  change _ = tangentValue n c t * centerM n t / (√K * centerD n K t) at hβ
  have hu' : 0 ≤ -centerB n t := by
    have := mul_nonneg (SignedTangent.slope_nonneg hn ht) hq.le
    rwa [hu, div_mul_cancel₀ _ hq.ne'] at this
  rw [hl,hu,hβ]
  refine ⟨(le_div_iff₀ (mul_pos hK hm)).mpr ?_,(div_le_iff₀ (mul_pos hK hm)).mpr ?_,
    (le_div_iff₀ (mul_pos hK hd)).mpr ?_,(div_le_iff₀ hq).mpr h.slope,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,mul_pow,sq_sqrt hk.le,one_pow,← mul_assoc]
    exact h.lower
  · apply le_of_sq_le_sq _ (mul_nonneg (by split <;> norm_num) (mul_pos hK hm).le)
    rw [mul_pow,mul_pow,sq_sqrt hk.le,one_pow,← mul_assoc]
    exact h.upper
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hγ hm.le)
    apply le_of_sq_le_sq _ (mul_pos h.positive hm).le
    rw [mul_pow,mul_pow,sq_sqrt hk.le,mul_left_comm,← mul_pow]
    exact h.beta
  · have hγ' : s.b.curvature * centerQ n t * centerD n K t ≤
        tangentValue n c t * K * -centerB n t := by
      refine h.curvature.trans ?_
      rw [neg_mul,neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hk.le) hu'
    rw [show tangentValue n c t * centerM n t / (√K * centerD n K t) * K *
        (-centerB n t / centerQ n t) * (K * (1 / (√K * centerM n t))) =
        tangentValue n c t * K * -centerB n t / (centerQ n t * centerD n K t) by
      field_simp
      rw [sq_sqrt hk.le]]
    exact (le_div_iff₀ (mul_pos hq hd)).mpr (by rwa [← mul_assoc])

/-- At a positive exit the normalized Z moment lies in [1-1/n,1].
The lower bound is exactly the tilted order of the two tail laws. -/
theorem kernel_sandwich (hn : 3 < (n:ℝ)) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t) :
    centerM n t ≤ angularN n t ∧ angularN n t ≤ angularM n t := by
  constructor
  · apply le_of_mul_le_mul_left _ (SignedTangent.H_pos hn ht)
    unfold centerM
    rw [angular_h_mass hn ht,angularN_eq hn ht ht₀.ne']
    exact SignedTangent.tilted_order hn ht
  have hi : IntegrableOn (angularKernel n t) (Set.Ioi (0:ℝ)) := by
    by_contra h
    exact (mass_pos_ray hn ht).ne' (integral_undef h)
  apply integral_mono_ae (integrable_ray hn ht₀.le ht continuous_fst) hi
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  have h₁ : angularZ n t y ≤ 1 := by
    unfold angularZ
    exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  exact mul_le_of_le_one_left (by unfold angularKernel; positivity) h₁

/-- The explicit regular reference is always within 1/n of the tangent
root. This also avoids prescribing a numerical bracket for T₀. -/
theorem reference_bounds (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n)
    (ht₀ : 0 < t) (he : SignedTangent.H n t = K * SignedTangent.L n t)
    (hu : tangentRoot n K t ≤ 1) :
    reference n K t ∈ Set.Icc (0:ℝ) 1 ∧ |reference n K t - tangentRoot n K t| ≤ 1/n := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hk' := sqrt_pos.mpr hk
  have hk₁ := sub_pos.mpr hs.2.1
  have ha : 0 < a₀ := div_pos hk₁ hn₁
  have hz : 0 < reference n K t := div_pos (mul_pos hk' ht₀) (mul_pos hn' ha)
  obtain ⟨h,_,_,hl,_⟩ := tangent_center_formulas hn hk ht ht₀ he 1
  have h₁ : √K * angularN n t * reference n K t = 1 := by
    unfold reference regularA
    field_simp
    rw [sq_sqrt hk.le]
    field_simp at h
    linarith only [h]
  have h₂ : √K * centerM n t * tangentRoot n K t = 1 := by
    rw [mul_assoc] at hl
    change _ = 1 / (√K * centerM n t) at hl
    have hp : 0 < tangentRoot n K t := mul_pos hk' (SignedTangent.L_pos hn ht)
    rw [hl] at hp ⊢
    exact mul_div_cancel₀ 1 (one_div_pos.mp hp).ne'
  have hm : 0 < √K * centerM n t := pos_of_mul_pos_left
    (show 0 < √K * centerM n t * tangentRoot n K t by rw [h₂]; norm_num)
    (mul_pos hk' (SignedTangent.L_pos hn ht)).le
  obtain ⟨hlo,hhi⟩ := kernel_sandwich hn ht ht₀
  have h₃ : reference n K t ≤ tangentRoot n K t := by
    apply le_of_mul_le_mul_left _ hm
    rw [h₂,← h₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hk'.le) hz.le
  have h₄ : (1-1/(n:ℝ)) * tangentRoot n K t ≤ reference n K t := by
    apply le_of_mul_le_mul_left _ (mul_pos hk' (mass_pos_ray hn ht))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hk'.le) hz.le)
    rw [h₁]
    unfold centerM at h₂
    linarith only [h₂]
  refine ⟨⟨hz.le,h₃.trans hu⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h₃)]
  linarith only [h₄,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/(n:ℝ))]

/-- The regular centroid is on the upper side of the root by the
`L`-tangent. The price tangent then pays for its squared displacement.
This estimate does not assume a preliminary bound on the regular gap. -/
theorem regular_displacement (hs : s.Covers n K)
    (ht : t ∈ SignedTangent.band n) (he : SignedTangent.H n t = K * SignedTangent.L n t)
    (hc : 0 < c) (hl : s.b.root ≤ tangentRoot n K t) (hb : s.b.beta ≤ tangentBeta n K c t) :
    ∑ i, (avg D₀ K i - tangentRoot n K t)^2 ≤
      4 * ∑ i, (c * rayMean (regularForm n K) i - tangentValue n c t) := by
  obtain ⟨hn,hk,hkn,hd,_,_,_,ha,_⟩ := hs.bounds
  have hn' : 3 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk₀ := zero_lt_one.trans hk
  have hM := (Fields.regular_geometry hs).signed
  have ht' := regular_tangents hn' hk hkn ht he hc
  have hu := SignedTangent.slope_nonneg hn' ht
  have hσ : 1/2 ≤ radialScale n := by
    refine le_trans ?_ (radialScale_bounds hn₀).1
    have : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hσ' : 0 < radialScale n := by linarith
  let b := avg D₀ K
  let ℓ := tangentRoot n K t
  let β := tangentBeta n K c t
  let u := SignedTangent.slope n t
  have hβ : 1/2 ≤ β := by
    exact le_trans (by cases s <;> norm_num [Strip.b]) hb
  have hℓ : 0 ≤ ℓ := le_trans (by cases s <;> norm_num [Strip.b]) hl
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hsym (j : Fin n) : b j = b i := by
    apply mul_left_cancel₀ hσ'.ne'
    exact (angularW_coordinate_mean hM hn₀ hk₀ j).2.symm.trans
      ((regular_coordinate_mean_eq d₀ a₀ K j i).trans (angularW_coordinate_mean hM hn₀ hk₀ i).2)
  have hg : gram D₀ d₀ a₀ b i = K * b i := by
    have hsum : ∑ j, b j = (n:ℝ)*b i := by
      rw [sum_congr rfl (fun j _ => hsym j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [gram,hsum,LinearMap.zero_apply,Pi.zero_apply]
    linarith only [congrArg (fun r => r * b i) ha]
  have hv : radialScale n ^ 2 * b i * gram D₀ d₀ a₀ b i ≤ K :=
    regular_survival hn₀ hk₀ hd.le ha i
  rw [hg] at hv
  have hbi : b i ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_left _ hk₀
    linarith only [hv,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hσ 2)
      (mul_nonneg hk₀.le (sq_nonneg (b i)))]
  let x := tangentCoordinate (gram D₀ d₀ a₀) K ℓ b
  have hx : K*ℓ*x i = K*(b i-ℓ) := by
    have hc' : gram D₀ d₀ a₀ b i = K*ℓ*(1+x i) := ht'.coordinate i
    linarith only [hc',hg]
  have h₁ : ℓ - u*(K*ℓ*x i) ≤ b i := ht'.lTangent i
  rw [hx] at h₁
  have hu' : 0 ≤ u := hu
  have h₂ : 0 ≤ b i - ℓ := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+K*u by positivity)
    linarith only [h₁]
  have h₃ : β*(1+K*u)*(K*ℓ*x i) ≤ c * rayMean (regularForm n K) i - tangentValue n c t :=
    ht'.fTangent i
  rw [hx] at h₃
  have hβ' : 0 < β := by linarith
  have h₄ : 1/2 ≤ β*(1+K*u)*K :=
    hβ.trans (le_trans (le_mul_of_one_le_right hβ'.le (by nlinarith))
      (le_mul_of_one_le_right (by positivity) hk.le))
  change (b i - ℓ)^2 ≤ _
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ h₂,
    mul_le_mul_of_nonneg_right (show b i - ℓ ≤ 2 by linarith) h₂]

private lemma regular_second (hs : s.Covers n K) {ℓ B : ℝ}
    (hcent : ∑ i, (avg D₀ K i - ℓ)^2 ≤ B^2) (hb : 0 ≤ B)
    (hl : ℓ ≤ 1) (hz : |z-ℓ| ≤ 1.3/n) :
    mean D₀ K (fun w => ∑ i, (exitT D₀ d₀ a₀ K i w-z)^2) ≤ 72 + 8*B^2 := by
  have hn := hs.1
  have hN : 6 ≤ √n := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith
  have hK := one_le_sqrt.mpr hs.2.1.le
  have hn' : 0 < √n := by linarith
  have hk' : 0 < √K := by linarith
  have ha : 1/√K + 1/√n ≤ 2 := by
    linarith only [(div_le_iff₀ hk').mpr (by linarith : 1 ≤ 1*√K),
      (div_le_iff₀ hn').mpr (by linarith : 1 ≤ 1*√n)]
  have hs₂ : √((n:ℝ)/(n-2)) ≤ 2 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  have hm : √((n:ℝ)/(n-2))+B+1.3/√n + √2*2*(1+B/√n) ≤ 6+2*B := by
    have h2 : √2 ≤ 1.5 := by rw [sqrt_le_iff]; norm_num
    have h3 : B/√n ≤ B/6 := div_le_div_of_nonneg_left hb (by norm_num) hN
    have h4 : 1.3/√n ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
    linarith only [hs₂,h3,h4,hb,mul_le_mul_of_nonneg_right h2
      (show 0 ≤ 2*(1+B/√n) by positivity)]
  have h := (c7 (Fields.regular_geometry hs) hn hcent hl hz ha hb (by norm_num)
    (by norm_num) hm le_rfl).1
  exact h.trans (by linarith only [sq_nonneg (6-2*B)])

namespace Fields
variable (φ : Fields)

/-- The first inequality of (C5) before estimating the exit moments. -/
theorem regular_gap (hs : s.Covers n K) (tests : φ.Tests s n K c t)
    (hf : ∀ T ∈ Set.Icc (0:ℝ) 1, φ.F T - φ.F z ≤ 0.0000015*(T-z)^2) :
    (∑ i, (c * rayMean (regularForm n K) i - tangentValue n c t)) ≤
    n*(φ.F z - tangentValue n c t) + 0.0000015 *
      mean D₀ K (fun w => ∑ i, (exitT D₀ d₀ a₀ K i w-z)^2) := by
  have g := regular_geometry hs
  let T := exitT D₀ d₀ a₀ K
  let ρ := density (gram D₀ d₀ a₀) K
  have ht (i : Fin n) {f : ℝ → ℝ} (h : Continuous f) : Good (fun w => f (T i w)) := by
    obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).bddAbove_image h.abs.continuousOn
    exact exit_good g h.measurable (M := M) (fun x hx => hM ⟨x,hx,rfl⟩) i
  have hi (i : Fin n) : Good (fun w => (T i w-z)^2) := ht i (f := fun x => (x-z)^2) (by fun_prop)
  have hadd : mean D₀ K (fun w => ∑ i, (T i w-z)^2) =
      ∑ i, mean D₀ K (fun w => (T i w-z)^2) := by
    simp only [mean,sum_mul]
    exact integral_finsetSum _ (fun i _ => mean_int g (hi i))
  have h₁ (i) : mean D₀ K (φ.diag D₀ K i) ≤
      φ.F z + 0.0000015*mean D₀ K (fun w => (T i w-z)^2) := by
    have he : φ.diag D₀ K i = (fun w => φ.F (T i w)) := by
      funext w
      simp only [diag,LinearMap.zero_apply,Pi.zero_apply,mul_zero,add_zero,T]
    rw [he,← mean_mul,← mean_const g (φ.F z),
      ← mean_add g (Good.const _) ((Good.const _).mul (hi i))]
    apply integral_mono_ae (mean_int g (ht i φ.hF))
      (mean_int g ((Good.const _).add ((Good.const _).mul (hi i))))
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have hd := density_law g.signed (gram_continuous D₀ d₀ a₀) g.pos
      (by rw [Fintype.card_fin]; exact g.hn) D₀
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hf (T i w) (exitT_bounds g.signed g.pos hw i)]) (hd.pos w).le
  have h₂ := sum_le_sum (s := univ) (fun i _ => h₁ i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← hadd] at h₂
  rw [sum_sub_distrib,← φ.regular_price hs tests,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold T at h₂
  linarith only [h₂]

/-- The regular gap pays for the regular displacement, so the second
moment on the right of (C5) can be absorbed without assuming (C6). -/
theorem c5 (hs : s.Covers n K) (tests : φ.Tests s n K c t)
    (ht : t ∈ SignedTangent.band n) (he : SignedTangent.H n t = K * SignedTangent.L n t)
    (hc : 0 < c) (hl : s.b.root ≤ tangentRoot n K t) (hu : tangentRoot n K t ≤ 1)
    (hb : s.b.beta ≤ tangentBeta n K c t) (hz : |z-tangentRoot n K t| ≤ 1.3/n)
    (hcost : n*(φ.F z-tangentValue n c t) ≤ s.b.delta-0.001)
    (hf : ∀ T ∈ Set.Icc (0:ℝ) 1, φ.F T - φ.F z ≤ 0.0000015*(T-z)^2) :
    (∑ i, (c * rayMean (regularForm n K) i - tangentValue n c t)) ≤ s.b.delta := by
  let Δ := ∑ i, (c * rayMean (regularForm n K) i - tangentValue n c t)
  have hd := regular_displacement hs ht he hc hl hb
  have hp : 0 ≤ 4*Δ := (sum_nonneg fun _ _ => sq_nonneg _).trans hd
  have hcent : ∑ i, (avg D₀ K i - tangentRoot n K t)^2 ≤ (√(4*Δ))^2 := by
    rw [sq_sqrt hp]
    exact hd
  have h₂ := regular_second hs hcent (sqrt_nonneg _) hu hz
  rw [sq_sqrt hp] at h₂
  have h₃ := φ.regular_gap hs tests hf
  have hδ : s.b.delta ≤ 0.159 := by cases s <;> norm_num [Strip.b]
  unfold Δ at h₂
  linarith only [h₂,h₃,hcost,hδ]

/-- Reduction of all regular centering inequalities to the scalar kernel,
reference and diagonal tests. No regular angular-law estimate is input. -/
theorem center (hs : s.Covers n K) (tests : φ.Tests s n K c t)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t)
    (h : RootSigns s n K c t γ) (hF : φ.RegularF n K c)
    (hcost : -(n:ℝ) * diagonalCorrection n K (reference n K t) t φ.H ≤ s.b.delta-0.001)
    (hf : ∀ T ∈ Set.Icc (0:ℝ) 1, φ.F T - φ.F (reference n K t) ≤
      0.0000015*(T-reference n K t)^2) : Center s n K c t := by
  obtain ⟨hl,hu,hb,hu',hq⟩ := h.bounds hs ht ht₀ he
  have hu₁ := hu.trans (by split <;> norm_num : (if s = .first then (0.90:ℝ) else 0.96) ≤ 1)
  obtain ⟨hz,hd⟩ := reference_bounds hs ht ht₀ he hu₁
  refine ⟨h.pos,ht,he,hl,hu,hb,hu',hq,
    φ.c5 hs tests ht he h.pos hl hu₁ hb (hd.trans (div_le_div_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg n))) ?_ hf⟩
  rw [hF _ hz,axis_reference hs]
  linarith only [hcost]

end Fields
end
end SphericalCovering.AngularLoss.Exterior
