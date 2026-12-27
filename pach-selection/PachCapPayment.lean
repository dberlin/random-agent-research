module

public import PachCap
public import PachCompletion
public import PachScaling

/-! # Paying the enlarged determinant loss under the normalized row law -/

@[expose] public section
namespace PachSelection

open Filter Real WithLp

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {C x : ℝ}

/-- The cap and determinant arguments use the very same masked original
    rows. In particular the normalization radii cancel even for thin hulls. -/
theorem NormalizedRows.det_lower {c : CappedRows p v m C} (n : NormalizedRows c x)
    (hx : 10000000000 ≤ x) (hd : 0 < d)
    (hε : 2 * (d : ℝ) / C ≤ exp (-(x / 1000000000) / 2) / 2)
    (hv : ∀ i j, ‖toLp 2 (v i j)‖ = 1) (hpv : ∑ i, frameMoment (p i) (v i) = 1) :
    exp (-(10 * d * exp (-(x / 1000000000) / 2))) /
      (C ^ 2 * capDimension d m) ^ ((d : ℝ) / m) ≤ n.U := by
  obtain ⟨hsum, htr, htotal⟩ := c.masked_moments hv hpv
  have hC := zero_lt_one.trans c.hC
  apply n.lower hd
  intro M hM
  exact enlarged_determinant_bound c.w v c.K hd hx c.compact c.convex c.zero c.unit c.w_nonneg
    c.w_sum c.w_mem hsum htr htotal (by positivity) hε hM

/-- With the quartic cap the masked trace loss is at most `1/(2d)`,
    already sufficient for the much slower forcing scale. -/
theorem eventually_cap_deficit : ∀ᶠ k : ℕ in atTop,
    let d := (k : ℝ) + 1
    let x := log d / 8
    10000000000 ≤ x ∧ 1 < d ^ 4 ∧ 2 * d / d ^ 4 ≤ exp (-(x / 1000000000) / 2) / 2 := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 80000000000)] with k hd hl
  intro d x
  change 2 ≤ d at hd
  change 80000000000 ≤ log d at hl
  have hd0 : 0 < d := by linarith only [hd]
  refine ⟨by unfold x; linarith only [hl], one_lt_pow₀ (by linarith only [hd]) (by norm_num), ?_⟩
  calc
    _ ≤ exp (-log d) / 2 := by
      rw [exp_neg, exp_log hd0]
      field_simp
      nlinarith only [hd]
    _ ≤ _ := div_le_div_of_nonneg_right (exp_le_exp.mpr (by unfold x; linarith only [hl]))
      (by norm_num)

end PachSelection
