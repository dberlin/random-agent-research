module
public import ScoreLaw
public import KmtCompare
public import BrownianGrid
public import SurvivalScale

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Filter Real
open scoped Topology
variable {α : Type} [Fintype α] (p : Walk α)

/-- One pair of constants works simultaneously at every barrier. The two extra
powers of `n+1` absorb both the coupling and the interpolation failures. -/
theorem normal_bounds : ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
    normalBand ((h / p.sigma + (-D) * logLength n) / √(n:ℝ)) - C / (n+1:ℝ)^2 ≤
      p.survive n h ∧
    p.survive n h ≤ normalBand ((h / p.sigma + (D+1) * logLength n) / √(n:ℝ)) +
      C / (n+1:ℝ)^2 := by
  obtain ⟨hB,hm,hv⟩ := p.scoreLaw_standard
  obtain ⟨lam,K,A,hl,hk,hcomp⟩ := grid_compare p.scoreLaw hB hm hv
  let D := ((A:ℝ)+2)/lam
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,K+4,hd,by linarith,?_⟩
  filter_upwards [eventually_gt_atTop 0, logLength_tendsto.eventually_ge_atTop 6] with n hn hl₆
  intro h
  have hh := logLength_nonneg n
  have hc := hcomp n hn (h / p.sigma) (D * logLength n) (by positivity)
  have he : K * (n:ℝ)^A / exp (lam * (D * logLength n)) ≤ K / (n+1:ℝ)^2 :=
    coupling_tail hl hk A n
  have hi := interpolation_tail hl₆
  rw [survive_grid]
  constructor
  · rw [neg_mul, ← sub_eq_add_neg]
    apply le_trans _ hc.1
    exact sub_le_sub (gaussian_max_bounds n hn _ _ hh).1
      (he.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
  · rw [add_mul, one_mul, ← add_assoc, add_div K, add_comm (K / _), ← add_assoc]
    exact hc.2.trans (add_le_add ((gaussian_max_bounds n hn _ _ hh).2.trans (add_le_add le_rfl hi)) he)

/-- A fixed logarithmic shift of the barrier leaves the leading survival constant unchanged. -/
theorem shifted_survival (d : ℝ) : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
    p.survive n (logLength n ^ 2 + d * logLength n)) atTop (𝓝 (√(2 / π) / p.sigma)) := by
  obtain ⟨D,C,_,hc,h⟩ := p.normal_bounds
  have shift (x t : ℝ) : x ^ 2 / p.sigma + (d / p.sigma + t) * x =
      (x ^ 2 + d * x) / p.sigma + t * x := by ring
  have lo := (shifted_limit p.sigma_pos normalBand_slope (d / p.sigma + -D)).sub (scaled_error hc.le)
  have hi := (shifted_limit p.sigma_pos normalBand_slope (d / p.sigma + (D+1))).add (scaled_error hc.le)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [h] with n hn
    rw [← mul_sub, shift]
    exact mul_le_mul_of_nonneg_left (hn _).1 (by positivity)
  · filter_upwards [h] with n hn
    rw [← mul_add, shift]
    exact mul_le_mul_of_nonneg_left (hn _).2 (by positivity)

/-- Sharp survival probability at the moving barrier in (1), with variance
computed from the actual step law. No approximation hypotheses are needed. -/
theorem sharp_survival : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
    p.survive n (logLength n ^ 2)) atTop (𝓝 (√(2 / π) / p.sigma)) := by
  simpa only [zero_mul, add_zero] using p.shifted_survival 0

/-- A shell of logarithmic width contributes negligibly on the survival scale. -/
theorem thin_shell (D : ℝ) : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
    (p.survive n (logLength n ^ 2 + D * logLength n) -
      p.survive n (logLength n ^ 2 - D * logLength n))) atTop (𝓝 0) := by
  simpa only [sub_self, neg_mul, ← sub_eq_add_neg, mul_sub] using
    (p.shifted_survival D).sub (p.shifted_survival (-D))

end
end CriticalOverlap.Walk
