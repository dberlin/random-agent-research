module
public import RadialWindow
public import SurvivalScale
public import NormalSlope

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

theorem survival_parameters {σ : ℝ} (hσ : 0 < σ) (d : ℝ≥0) (s : ℕ → ℝ≥0)
    (hs : ∀ n, 0 < s n)
    (hx : Tendsto (fun n => (logLength n ^ 2 / σ) / √(s n:ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (s n:ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    let x := fun n => (logLength n ^ 2 / σ) / √(s n:ℝ)
    let v := fun n : ℕ => √(s n:ℝ) / √((n:ℝ) - ((s n:ℝ) + (s n:ℝ)*(d:ℝ)))
    let p := fun n : ℕ => normalBand ((logLength n ^ 2 / σ) / √(n:ℝ))
    Tendsto x atTop (𝓝[>] 0) ∧ Tendsto v atTop (𝓝[>] 0) ∧
      Tendsto (fun n => p n / (x n * v n)) atTop (𝓝 (√(2 / π))) ∧
      ∀ᶠ n : ℕ in atTop, 0 < p n ∧ s n + s n * d < (n:ℝ≥0) := by
  intro x v p
  let r (n : ℕ) := (n:ℝ) - ((s n:ℝ) + (s n:ℝ)*(d:ℝ))
  let y (n : ℕ) := (logLength n ^ 2 / σ) / √(n:ℝ)
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    exact_mod_cast h
  have hl := logLength_tendsto.eventually_gt_atTop 0
  have hs' (n : ℕ) : 0 < (s n:ℝ) := hs n
  have hr : Tendsto (fun n => r n / (n:ℝ)) atTop (𝓝 1) := by
    have h := (ht.mul_const (1 + (d:ℝ))).const_sub 1
    rw [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hn] with n hnp
    unfold r
    field_simp
  have hrp : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hn, hr.eventually_const_lt zero_lt_one] with n hnp h
    exact (div_pos_iff_of_pos_right hnp).mp h
  have hroot : Tendsto (fun n => √(r n) / √(n:ℝ)) atTop (𝓝 1) := by
    have h := hr.sqrt
    rw [sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [hrp] with n h
    exact sqrt_div h.le _
  have hy : Tendsto y atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := log_sq_div_sqrt.div_const σ
      rw [zero_div] at h
      exact h.congr' (Eventually.of_forall fun n => div_right_comm _ _ _)
    · filter_upwards [hn, hl] with n hnp hlp
      change 0 < y n
      unfold y
      positivity
  have hp := normalBand_slope.comp hy
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨hx, ?_⟩, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hl] with n hlp
    change 0 < x n
    exact div_pos (div_pos (pow_pos hlp _) hσ) (sqrt_pos.mpr (hs' n))
  · have h := ht.sqrt.div hroot one_ne_zero
    rw [sqrt_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hn] with n hnp
    change √((s n:ℝ) / (n:ℝ)) / (√(r n) / √(n:ℝ)) = √(s n:ℝ) / √(r n)
    rw [sqrt_div (hs' n).le, div_div_div_cancel_right₀ (by positivity : √(n:ℝ) ≠ 0)]
  · filter_upwards [hrp] with n h
    exact div_pos (sqrt_pos.mpr (hs' n)) (sqrt_pos.mpr h)
  · have h := hp.mul hroot
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hn, hl, hrp] with n hnp hlp hrn
    change p n / y n * (√(r n) / √(n:ℝ)) = p n / (x n * (√(s n:ℝ) / √(r n)))
    have hsn := hs' n
    unfold x y
    field_simp
  · filter_upwards [hrp, hy.eventually self_mem_nhdsWithin,
      hp.eventually_const_lt (by positivity : 0 < √(2 / π))] with n h hy' hp'
    refine ⟨(div_pos_iff_of_pos_right (show 0 < y n from hy')).mp hp', ?_⟩
    exact_mod_cast (sub_pos.mp h : (s n:ℝ) + (s n:ℝ)*(d:ℝ) < (n:ℝ))

end
end CriticalOverlap
