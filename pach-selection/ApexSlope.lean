module

public import ApexProduct

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope

open MeasureTheory Real Set

/-- The variable is the squared transverse radius in the regular simplex.
The upper endpoint one is enough; no density or atom hypothesis is needed. -/
abbrev Radius := Icc (0 : ℝ) 1

def mean (k : ℕ) := ((k : ℝ) - 1) / (k + 1)^2

def s (b : ℝ) := (√(1+b))⁻¹

def weight (k : ℕ) (b : Radius) := s b ^ k

def loss (k : ℕ) (b : Radius) := (1 - s b ^ 2) * weight k b

def shift (k : ℕ) (b : Radius) := s b * (1 - s b) * weight k b

def mass (k : ℕ) (μ : Measure Radius) := ∫ b, weight k b ∂μ

def deficit (k : ℕ) (μ : Measure Radius) := ∫ b, loss k b ∂μ

def drift (k : ℕ) (μ : Measure Radius) := ∫ b, shift k b ∂μ

def alpha (k : ℕ) (μ : Measure Radius) :=
  1 - (k : ℝ) / (k - 1) * (deficit k μ / mass k μ)

def beta (k : ℕ) (μ : Measure Radius) :=
  (k : ℝ) * ((drift k μ + deficit k μ / (k - 1 : ℝ)) / mass k μ)

variable {k : ℕ} {μ : Measure Radius}

theorem s_pos {x : ℝ} (hx : 0 ≤ x) : 0 < s x := by unfold s; positivity

theorem s_sq {x : ℝ} (hx : 0 ≤ x) : s x ^ 2 * (1+x) = 1 := by
  rw [s,inv_pow,sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem s_anti {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : s y ≤ s x := by
  unfold s
  exact inv_anti₀ (by positivity) (sqrt_le_sqrt (by linarith))

theorem s_le {x : ℝ} (hx : 0 ≤ x) : s x ≤ 1 := by
  simpa [s] using s_anti (le_refl 0) hx

theorem s_cont : Continuous (fun b : Radius => s b) := by
  unfold s
  exact (continuous_const.add continuous_subtype_val).sqrt.inv₀ (fun b =>
    (sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos b.property.1)).ne')

theorem weight_cont (k : ℕ) : Continuous (weight k) := s_cont.pow k

theorem loss_cont (k : ℕ) : Continuous (loss k) :=
  (continuous_const.sub (s_cont.pow 2)).mul (weight_cont k)

theorem shift_cont (k : ℕ) : Continuous (shift k) :=
  (s_cont.mul (continuous_const.sub s_cont)).mul (weight_cont k)

theorem weight_pos (k : ℕ) (b : Radius) : 0 < weight k b := pow_pos (s_pos b.property.1) _

private theorem loss_eq (k : ℕ) (b : Radius) : loss k b = b.val * s b ^ (k+2) := by
  have h := s_sq b.property.1
  have e : 1 - s b ^ 2 = b.val * s b ^ 2 := by linarith
  unfold loss weight
  rw [e,pow_add]
  ring

/-- Reverse covariance, in a pointwise form with the *unweighted* mean.
No inequality on reweighted expectations is assumed. -/
theorem signed (k : ℕ) (b : Radius) {u : ℝ} (hu : 0 ≤ u) :
    (1+u)*loss k b - u*weight k b ≤ (b.val-u)*s u^(k+2) := by
  have e : (1+u)*loss k b - u*weight k b = (b.val-u)*s b^(k+2) := by
    conv_lhs => lhs; rhs; rw [loss_eq]
    have h : weight k b = (1+b.val)*s b^(k+2) := by
      unfold weight
      rw [pow_add]
      linear_combination -s b ^ k * s_sq b.property.1
    rw [h]
    ring
  rw [e]
  rcases le_total u b.val with le|le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s_pos b.property.1).le (s_anti hu le) _)
      (sub_nonneg.mpr le)
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (s_pos hu).le (s_anti b.property.1 le) _)
      (sub_nonpos.mpr le)

variable [IsProbabilityMeasure μ]

theorem radius_integrable {f : Radius → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem mass_pos (k : ℕ) (μ : Measure Radius) [IsProbabilityMeasure μ] : 0 < mass k μ := by
  have h : Integrable (weight k) μ := radius_integrable (weight_cont k)
  apply lt_of_lt_of_le (show 0 < ∫ _ : Radius, s 1 ^ k ∂μ by
    simpa using pow_pos (s_pos (show (0:ℝ) ≤ 1 by norm_num)) k)
  apply integral_mono (integrable_const _) h
  exact fun b => pow_le_pow_left₀ (s_pos (by norm_num : (0:ℝ) ≤ 1)).le
    (s_anti b.property.1 b.property.2) _

theorem deficit_pos (hk : 2 ≤ k) (hm : (∫ b, b.val ∂μ) = mean k) : 0 < deficit k μ := by
  have k1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have h : 0 < mean k := by unfold mean; positivity
  apply lt_of_lt_of_le (show 0 < ∫ b : Radius, b.val*s 1^(k+2) ∂μ by
    rw [integral_mul_const,hm]
    exact mul_pos h (pow_pos (s_pos (by norm_num)) _))
  apply integral_mono ((radius_integrable continuous_subtype_val).mul_const _)
    (radius_integrable (loss_cont k))
  intro b
  rw [loss_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s_pos (by norm_num : (0:ℝ) ≤ 1)).le
    (s_anti b.property.1 b.property.2) _) b.property.1

theorem signed_integral (hk : 2 ≤ k) (hm : (∫ b, b.val ∂μ) = mean k) :
    (1+mean k)*deficit k μ ≤ mean k*mass k μ := by
  have k1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hu : 0 ≤ mean k := by unfold mean; positivity
  have hl : Integrable (loss k) μ := (radius_integrable (loss_cont k))
  have hw : Integrable (weight k) μ := radius_integrable (weight_cont k)
  have hb : Integrable (fun b : Radius => b.val) μ := (radius_integrable continuous_subtype_val)
  have h := integral_mono ((hl.const_mul (1+mean k)).sub (hw.const_mul (mean k)))
    ((hb.sub (integrable_const (mean k))).mul_const (s (mean k)^(k+2))) (fun b => signed k b hu)
  simp only [Pi.sub_apply,integral_sub (hl.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_mul_const,integral_sub hb (integrable_const _),hm,integral_const,probReal_univ,
    one_smul,sub_self,zero_mul] at h
  exact sub_nonpos.mp h

theorem drift_bounds (k : ℕ) (μ : Measure Radius) [IsProbabilityMeasure μ] :
    0 ≤ drift k μ ∧ 2 * drift k μ ≤ deficit k μ := by
  constructor
  · exact integral_nonneg fun b => mul_nonneg
      (mul_nonneg (s_pos b.property.1).le (sub_nonneg.mpr (s_le b.property.1))) (weight_pos k b).le
  · unfold drift deficit
    rw [← integral_const_mul]
    apply integral_mono ((radius_integrable (shift_cont k)).const_mul _)
      (radius_integrable (loss_cont k))
    intro b
    change 2 * shift k b ≤ loss k b
    unfold shift loss
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-s b)]) (weight_pos k b).le

private theorem arithmetic {K D W R : ℝ} (hk : 1 < K) (hd : 0 < D) (hw : 0 < W)
    (hr : 0 ≤ R) (hr' : 2*R ≤ D)
    (hs : (1+(K-1)/(K+1)^2)*D ≤ (K-1)/(K+1)^2*W) :
    let a := 1 - K/(K-1)*(D/W)
    let b := K*((R+D/(K-1))/W)
    0 < 1-a ∧ 1-a ≤ 1/(K+3) ∧ 0 < a ∧ 0 < b ∧ b ≤ (K+1)/2*(1-a) ∧
      0 < b/a ∧ b/a ≤ (K+1)/(2*(K+2)) ∧ (K+1)/(2*(K+2)) < 1/2 := by
  intro a b
  have k0 : 0 < K := by linarith
  have km : 0 < K-1 := by linarith
  have pos : 0 < 1-a := by unfold a; rw [sub_sub_cancel]; positivity
  have le : 1-a ≤ 1/(K+3) := by
    unfold a
    rw [sub_sub_cancel]
    field_simp at hs ⊢
    linarith only [hs]
  have ap : 0 < a := by
    have := (le_div_iff₀ (by positivity : 0 < K+3)).mp le
    nlinarith
  have bp : 0 < b := by unfold b; positivity
  have ub : b ≤ (K+1)/2*(1-a) := by
    unfold a b
    rw [sub_sub_cancel]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr' km.le]
  refine ⟨pos,le,ap,bp,ub,div_pos bp ap,?_,?_⟩
  · apply (div_le_div_iff₀ ap (by positivity)).mpr
    have t := (le_div_iff₀ (by positivity : 0 < K+3)).mp le
    linarith only [mul_le_mul_of_nonneg_right ub (show 0 ≤ 2*(K+2) by positivity),
      mul_le_mul_of_nonneg_left t (show 0 ≤ K+1 by positivity)]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- The slopes of the weighted ray formula; the exponent pair depends on the
reference law alone, not on an individual cone or its contact parameters. -/
theorem bounds (hk : 2 ≤ k) (hm : (∫ b, b.val ∂μ) = mean k) :
    let a := alpha k μ
    let b := beta k μ
    0 < 1-a ∧ 1-a ≤ 1/((k:ℝ)+3) ∧ 0 < a ∧ 0 < b ∧ b ≤ ((k:ℝ)+1)/2*(1-a) ∧
      0 < b/a ∧ b/a ≤ ((k:ℝ)+1)/(2*(k+2)) ∧ ((k:ℝ)+1)/(2*(k+2)) < 1/2 :=
  arithmetic (by exact_mod_cast (show 1 < k by omega) : (1:ℝ) < k) (deficit_pos hk hm)
    (mass_pos k μ) (drift_bounds k μ).1 (drift_bounds k μ).2 (signed_integral hk hm)

#check signed
#check signed_integral
#check bounds
#print axioms signed
#print axioms signed_integral
#print axioms bounds

end PachSelection.ApexSlope
