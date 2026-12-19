module
public import SharpSurvival

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

private lemma band_diff (x y : ℝ) : normalBand x - normalBand y ≤ 2 * |x-y| := by
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have bound (a b : ℝ) : |∫ t in a..b, f t| ≤ |b-a| := by
    rw [← Real.norm_eq_abs, ← one_mul |b-a|]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    apply (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (t-0)]))).trans
    exact inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.two_le_pi])
  have band (u : ℝ) : normalBand u = ∫ t in -(max u 0)..max u 0, f t := by
    rcases le_or_gt 0 u with hu | hu
    · have he : {z : ℝ | |z| ≤ u} = Set.Icc (-u) u := by ext; simp [abs_le]
      rw [max_eq_left hu, normalBand, he, measureReal_def,
        gaussianReal_apply_eq_integral _ one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
        intervalIntegral.integral_of_le (by linarith : -u ≤ u), integral_Icc_eq_integral_Ioc]
    · have he : {z : ℝ | |z| ≤ u} = ∅ := by
        ext z
        simp [not_le.mpr (hu.trans_le (abs_nonneg z))]
      simp [normalBand, he, max_eq_right hu.le]
  rw [band, band, intervalIntegral.integral_interval_sub_interval_comm
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  apply (add_le_add (bound _ _) (bound _ _)).trans
  rw [neg_sub_neg, abs_sub_comm (max y 0), two_mul]
  exact add_le_add (abs_max_sub_max_le_abs _ _ _) (abs_max_sub_max_le_abs _ _ _)

theorem survival_modulus : ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ x y : ℝ,
    |p.survive b x - p.survive b y| * √(b:ℝ) ≤ C * (logLength b + |x-y|) := by
  obtain ⟨D,K,hd,hk,h⟩ := p.normal_bounds
  have hs := p.sigma_pos
  let A := 2 * (2*D+1) + 2*K
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A + 2/p.sigma, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, logLength_tendsto.eventually_ge_atTop 1] with b hb hpos hl
  have hr : 0 < √(b:ℝ) := by positivity
  have he : K / (b+1:ℝ)^2 * √(b:ℝ) ≤ K * logLength b := by
    have ht : √(b:ℝ) ≤ (b+1:ℝ)^2 := by
      rw [sqrt_le_left (by positivity)]
      have : (b:ℝ) + 1 ≤ (b+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
      nlinarith [Nat.cast_nonneg (α := ℝ) b]
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K / (b+1:ℝ)^2)).trans ?_
    rw [div_mul_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_right hk.le hl
  have aux (x y : ℝ) : (p.survive b x - p.survive b y) * √(b:ℝ) ≤
      (A + 2/p.sigma) * (logLength b + |x-y|) := by
    let u := x / p.sigma + (D+1) * logLength b
    let v := y / p.sigma + (-D) * logLength b
    have hdif := mul_le_mul_of_nonneg_right (band_diff (u / √(b:ℝ)) (v / √(b:ℝ))) hr.le
    rw [← sub_div, abs_div, abs_of_pos hr, mul_assoc, div_mul_cancel₀ _ hr.ne'] at hdif
    have huv : |u-v| ≤ |x-y| / p.sigma + (2*D+1) * logLength b := by
      rw [show u-v = (x-y)/p.sigma + (2*D+1)*logLength b by unfold u v; ring]
      apply (abs_add_le _ _).trans
      rw [abs_div, abs_of_pos hs, abs_of_nonneg (mul_nonneg (by positivity) (logLength_nonneg b))]
    have hh := mul_le_mul_of_nonneg_right (sub_le_sub (hb x).2 (hb y).1) hr.le
    change (p.survive b x - p.survive b y) * _ ≤ (normalBand (u / _) + _ - (normalBand (v / _) - _)) * _ at hh
    apply le_trans (b := A * logLength b + 2 * (|x-y| / p.sigma))
    · unfold A
      linarith only [hh, hdif, huv, he]
    rw [add_mul A (2 / p.sigma), mul_add (2 / p.sigma),
      show 2 / p.sigma * |x-y| = 2 * (|x-y| / p.sigma) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) ha.le)
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (logLength_nonneg b)))
  intro x y
  rcases le_total (p.survive b y) (p.survive b x) with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact aux x y
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm x]
    exact aux y x

end
end CriticalOverlap.Walk
