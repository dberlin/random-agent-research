module

public import PachUpper
public import PachFinite
public import PachCapPayment
public import PachCapSchedule
public import PachShiftBody
public import PachLightLaw
public import PachTrimSchedule

/-! # The sharp bounds and normalized limit for the finite-color selection constant -/

@[expose] public section
namespace PachSelection

open Finset Real MeasureTheory Filter Topology Metric WithLp
open scoped Pointwise

/-- The light-row cost uses a density with the volume of the shift body already
in the denominator. Its factorial cancels the factorial in the proposed fraction. -/
private theorem retention_payment {f κ d H C B W P D R U : ℝ}
    (hf : 0 < f) (hκ : 0 < κ) (hd : 0 < d) (hB : 0 < B) (hP : 0 < P)
    (hcost : R * (8 * d ^ 2 * H * exp 1 * C * W) * P ≤ B * D)
    (hdet : D / P ≤ U) :
    (2 * (R / (f * κ))) * d * (H * κ / (B / (2 * f))) * (exp 1 * C) * W ≤ U / (2 * d) := by
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ hdet)
  rw [le_div_iff₀ hP]
  calc
    _ = R * (8 * d ^ 2 * H * exp 1 * C * W) * P / B := by field_simp; ring
    _ ≤ D := (div_le_iff₀ hB).mpr (by rw [mul_comm D]; exact hcost)

/-- A uniform bound for all finite lists of bases, with arbitrary positive row laws. -/
theorem eventually_weighted_rays : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    WeightedRays k (exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1))) := by
  classical
  obtain ⟨A, hA, horder⟩ := cap_schedule
  refine ⟨A, hA, ?_⟩
  have hentropy := (tendsto_add_atTop_nat 1).eventually shiftEntropy_log_eventually_le
  filter_upwards [eventually_ge_atTop 1, horder, eventually_trim_schedule,
    eventually_cap_deficit, hentropy] with k hk hmom htrim hdef hent
  let d := (k : ℝ) + 1
  let x := log d / 8
  let u := x / 1000000000
  let L := 4 * log d
  let b := exp (-(d ^ (-(1/8:ℝ))))
  let h := exp (-2 * u)
  let t := d ^ (-3 : ℤ)
  let C := d ^ 4
  let V₀ := b ^ k / (2 * (k.factorial : ℝ))
  let H := shiftEntropy (k+1) (exp (-x)) h L t
  let R := exp (-(A * d ^ (1 - (1 : ℝ) / 16000000000)))
  let r := R / ((k.factorial : ℝ) * ballKappa (k+1))
  have hd : 0 < d := by unfold d; positivity
  have hcast : ((k+1 : ℕ) : ℝ) = d := by simp [d]
  have hk' : 1 < k+1 := by omega
  have hk0 := Nat.succ_pos k
  have hκ := ballKappa_pos hk0
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hr : 0 < r := div_pos (exp_pos _) (mul_pos hf hκ)
  obtain ⟨hx, hC, hε⟩ := hdef
  obtain ⟨hl, hl', htail, hb, hb', ha, hB, hc, hsmall, hgap, hmean, hprob, hfail⟩ := htrim
  obtain ⟨m, hm, he, hprice⟩ := hmom
  have hL : 0 < L := zero_lt_one.trans hl
  have ht : 0 < t := by unfold t; positivity
  have hh : 0 < h := exp_pos _
  have hV : 0 < V₀ := div_pos (pow_pos hb _) (by positivity)
  have hH : 0 < H := shiftEntropy_pos _ _ _ hL ht
  have hδ : d ^ (-(1/8:ℝ)) = exp (-x) := by
    rw [Real.rpow_def_of_pos hd]
    unfold x
    congr 1
    ring
  simp only [hcast, hδ] at hent
  have hcost := hprice H hH hent
  choose Q hQ hconv h0 hcent hR hbox hvol using fun i : Fin (k+1) =>
    exists_shift_body hk i hb hl hl' htail
  have hball (i) : Q i ⊆ closedBall 0 (L / √((k+1 : ℕ) : ℝ)) := by
    rw [hcast]
    exact (hR i).trans (closedBall_subset_closedBall (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hL.le hb') (sqrt_nonneg _)))
  intro η _ _ p hp hs V hinv
  apply radial_selection V p hp hs hinv
  intro X hu hdet hsum
  obtain ⟨c⟩ := exists_cappedRows p X hp hs hdet (fun i j => (hu i j).le) hm he hC
  obtain ⟨N⟩ := c.normalized hk0 (show 0 ≤ x by exact le_trans (by norm_num) hx)
  have hdet' := N.det_lower hx hk0 (by rw [hcast]; exact hε) hu hsum
  rw [hcast] at hdet'
  have hscale : 0 < (C ^ 2 * capDimension (k+1) m) ^ (d / (m : ℝ)) := by
    have := capDimension_pos hk0 m
    have hC0 : 0 < C := zero_lt_one.trans hC
    positivity
  have hpay := retention_payment hf hκ hd (pow_pos hb k) hscale hcost hdet'
  have hlaw := N.light_law hk' ht hh hL hV Q hQ hconv h0 hcent hball hvol
  have hE : 1 ≤ exp 1 * C := one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr zero_le_one) hC.le
  have hcharge : 0 ≤ H * ballKappa (k+1) / V₀ := by positivity
  obtain ⟨T, hT, hcommon⟩ := weighted_light_retention (α := 2*r) (good := c.good)
    (c := d ^ (-(5/4:ℝ))) (ε := d ^ (-7:ℤ)) hk0 hm (fun i j => (hp i j).le) hs
    N.hdet N.U_pos N.Z (zero_lt_one.trans hC) (by rw [N.Z]; exact N.bad_tilt) hE hcharge hh.le
    N.compact N.convex (fun i => interior_subset (N.interior_zero i)) N.symmetric N.volume_pos
    N.mem (by rw [N.Z]; exact N.moment) hQ hbox hlaw ha hB hc
    (by rw [hcast]; exact hsmall) (by rw [hcast]; exact hgap) (by rw [hcast]; exact hmean)
    (by rw [hcast]; exact hprob) (by positivity)
    (by rw [hcast, Nat.add_sub_cancel]; exact hpay) (by rw [hcast]; exact hfail)
  choose s hsp hse using N.scale
  refine ⟨T, fun i => ?_, HasCommonRay.of_scale (a := s) hcommon hsp hse⟩
  exact (show r = 2*r/2 by ring).le.trans (hT i)

/-- Arbitrary finite weighted classes, with neither a position nor a cardinality condition. -/
theorem eventually_weighted_guarantees : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    WeightedGuarantees k (exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1))) := by
  obtain ⟨A, hA, h⟩ := eventually_weighted_rays
  refine ⟨A, hA, h.mono fun k hk => hk.weighted ?_⟩
  exact div_pos (exp_pos _) (mul_pos (by exact_mod_cast Nat.factorial_pos k)
    (ballKappa_pos (Nat.succ_pos k)))

/-- The finite common-point guarantee, with the original laws and sharp residual. -/
theorem eventually_guarantees : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    Guarantees k (exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1))) := by
  obtain ⟨A, hA, h⟩ := eventually_weighted_guarantees
  exact ⟨A, hA, h.mono fun _ hg => hg.guarantees⟩

/-- The lower bound is on the supremum defined from actual finite sets. -/
theorem selectionConstant_lower : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1)) ≤ selectionConstant k := by
  obtain ⟨A, hA, h⟩ := eventually_guarantees
  exact ⟨A, hA, h.mono fun _ hg => hg.le_selectionConstant⟩

/-- The quantitative logarithmic form of Theorem 1. -/
theorem selectionConstant_log_rate : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    |log (selectionConstant k) - (k : ℝ) / 2 * log (exp 1 / (2 * π * k))| ≤
      C * (k : ℝ) ^ (1 - (1 : ℝ) / 16000000000) := by
  obtain ⟨A, hA, hl⟩ := selectionConstant_lower
  exact log_rate_of_selection_bounds (ν := (1 : ℝ) / 16000000000) (by norm_num) hA hl
    ((eventually_gt_atTop 0).mono fun _ hk => selectionConstant_upper hk)

/-- The sharp exponential rate of Pach’s selection constant. -/
theorem selectionConstant_limit :
    Tendsto (fun k : ℕ => √(k : ℝ) * selectionConstant k ^ (1 / (k : ℝ))) atTop
      (𝓝 (√(exp 1 / (2 * π)))) := by
  obtain ⟨A, hA, hl⟩ := selectionConstant_lower
  exact limit_of_selection_bounds (ν := (1 : ℝ) / 16000000000) (by norm_num) (by norm_num) hA hl
    ((eventually_gt_atTop 0).mono fun _ hk => selectionConstant_upper hk)

end PachSelection

end
