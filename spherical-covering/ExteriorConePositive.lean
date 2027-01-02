module

public import ExteriorCertified
public import ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set SignedTangent ConeTransfer

variable {s : Strip} {n : ℕ} {K T x : ℝ}

theorem ratio_mem (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x) :
    angularN n x / angularM n x ∈ Icc (0:ℝ) 1 := by
  have hm := mass_pos_ray hn hx
  have hi : IntegrableOn (angularKernel n x) (Ioi (0:ℝ)) := by
    by_contra h
    exact hm.ne' (integral_undef h)
  constructor
  · rw [Axis.retained_eq hn hx]
    have hp : 0 < (n:ℝ) := by linarith
    exact (div_pos (div_pos (q_pos hp (by linarith) hx) (J_pos hp (by linarith) hx)) hm).le
  rw [div_le_one hm]
  apply integral_mono_ae (integrable_ray hn hx₀ hx continuous_fst) hi
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy₀ : 0 < y := hy
  have hz : angularZ n x y ≤ 1 := inv_le_one_of_one_le₀
    (one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  exact mul_le_of_le_one_left (by unfold angularKernel; positivity) hz

/-- The initial Wallis product and `N ≤ M` suffice without estimating either mass separately. -/
theorem mean_excess_le (hn : 41 ≤ (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x) :
    SignedTangent.L n x ≤ 0.83 := by
  have h₃ : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  refine ((SignedTangent.order h₃ h₀ hx hx₀).2.2).trans ?_
  rw [L_formula,mul_zero,zero_mul,sub_zero,mul_one]
  let d := 1-1/(n:ℝ)
  have hd : 40/41 ≤ d := by
    unfold d
    linarith [one_div_le_one_div_of_le (by norm_num) hn]
  have hm := mass_pos_ray h₃ h₀
  have he : 0 < d * angularM n 0 := mul_pos (by linarith) hm
  have hw := C14.initial_product (n := n) (by linarith)
  rw [Diagonal.base,Diagonal.retained] at hw
  have hr := (div_le_one hm).mp (ratio_mem h₃ h₀ le_rfl).2
  have hl : 3/2 ≤ d * angularM n 0 * angularM n 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hr he.le)
    rw [show d * angularM n 0 * angularN n 0 = π/2 from hw]
    linarith [Real.pi_gt_three]
  have hsq := mul_le_mul hd hl (by norm_num) (by linarith)
  rw [← mul_le_mul_iff_left₀ he,show SignedTangent.H n 0 * (d * angularM n 0) = 1 from
    angular_h_mass h₃ h₀]
  by_contra! h
  have hu := mul_self_lt_mul_self (by positivity) h
  linarith only [hsq,hu]

theorem excess_formula (h₃ : 3 < (n:ℝ)) (hx : x ∈ band n) :
    SignedTangent.L n x = SignedTangent.H n x - x*(angularN n x/angularM n x) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hh := angular_h_mass h₃ hx
  have hm := mass_pos_ray h₃ hx
  rw [L_formula,← Axis.retained_eq h₃ hx,show ((n:ℝ)-1)/n = 1-1/(n:ℝ) by field_simp]
  apply mul_right_cancel₀ hm.ne'
  rw [sub_mul (SignedTangent.H n x),mul_assoc x,div_mul_cancel₀ _ hm.ne']
  linarith only [congrArg (fun u => x*angularN n x*u) hh]

theorem hazard_le (hn : 41 ≤ (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x) :
    SignedTangent.H n x ≤ x + 0.83 := by
  have h₃ : 3 < (n:ℝ) := by linarith
  have he := excess_formula h₃ hx
  linarith only [he,mean_excess_le hn hx hx₀,mul_le_of_le_one_right hx₀ (ratio_mem h₃ hx hx₀).2]

theorem rayY_bounds (hn : 41 ≤ (n:ℝ)) (hx : x ∈ band n) (hx₀ : 0 ≤ x) (K : ℝ) :
    0 ≤ rayAverage n x (rayY n K x) ∧ rayAverage n x (rayY n K x) ≤ 0.83*√K := by
  have h₃ : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hw : angularTailWeight n x ≠ 0 :=
    left_ne_zero_of_mul (show angularTailWeight n x * angularM n x ≠ 0 by
      rw [angular_tail_mass h₃ hx]
      exact (q_pos hp (by linarith) hx).ne')
  have h := angular_tail_affine h₃ hx K 1 0 0
  simp only [one_mul,zero_mul,add_zero,← angular_tail_mass h₃ hx] at h
  have he : rayAverage n x (rayY n K x) = √K*SignedTangent.L n x := by
    rw [rayAverage,div_eq_iff (mass_pos_ray h₃ hx).ne',mul_comm,
      ← mul_right_inj' hw,← mul_assoc]
    exact h
  rw [he,mul_comm (√K)]
  exact ⟨mul_nonneg (SignedTangent.L_pos h₃ hx).le (sqrt_nonneg _),
    mul_le_mul_of_nonneg_right (mean_excess_le hn hx hx₀) (sqrt_nonneg _)⟩

theorem rayV_bounds (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : √K ≤ x) :
    0 ≤ rayV n K T x ∧ rayV n K T x ≤ √K*x := by
  obtain ⟨hn,hk,_,_,_,ha,_,he,_⟩ := hs.bounds
  have hk' : 0 < K := by linarith
  have hu : axis n K T ≤ √K := by
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ n*regularA n K/√K) hT.2).trans
    rw [div_le_iff₀ (sqrt_pos.mpr hk'),mul_self_sqrt hk'.le]
    linarith
  exact ⟨mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (hu.trans hx)),
    mul_le_mul_of_nonneg_left (sub_le_self x (axis_band hs hT).1) (sqrt_nonneg _)⟩

theorem rayV_ratio_bounds (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ band n) (hx₀ : √K ≤ x) :
    0 ≤ rayV n K T x * (angularN n x / angularM n x) ∧
    rayV n K T x * (angularN n x / angularM n x) ≤ √K*x := by
  obtain ⟨hv,hu⟩ := rayV_bounds hs hT hx₀
  obtain ⟨hz,hz'⟩ := ratio_mem (by linarith [hs.1]) hx ((sqrt_nonneg _).trans hx₀)
  exact ⟨mul_nonneg hv hz,(mul_le_of_le_one_right hv hz').trans hu⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone
