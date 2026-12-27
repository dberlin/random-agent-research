module

public import ConfidenceScore
 import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Confidence
open scoped BigOperators
open Finset JumpCharge SpectralThinning TransportPin

variable {I : Type*} [Fintype I] [DecidableEq I] {P : Cube I → ℝ} {d : ℕ} {p s : ℝ}

private theorem exponential (s : ℝ) : (1/8:ℝ)^⌈s⌉₊ ≤ Real.exp (-2*s) := by
  have he : Real.exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h : (1/8:ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 2) he
  refine (pow_le_pow_left₀ (by norm_num) h ⌈s⌉₊).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil s])

/-- Except for this probability over independent live sets and the exterior signs,
    thresholding at the conditional mean predicts the threshold with error at most exp(-2s).
    The convention at zero is arbitrary and the confidence parameter is real. -/
theorem high_confidence (hp : Poly univ d P) (hd : 1 ≤ d) (zero : Bool)
    (h : 0 ≤ p) (h' : p ≤ 1) (hs : 1 ≤ s) :
    splitAvg univ p (fun H => 𝔼 x,
      if Real.exp (-2*s) < error P zero H x then (1:ℝ) else 0) ≤
      960 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (p*s) := by
  let m := ⌈s⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have ht : (m:ℝ) ≤ 2*s := by
    have hl : (m:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h₁ := (RationalTilt.iid_fraction_on_masks hp hd h h' (show (0:ℝ) ≤ 4*m by positivity)).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 32)).trans ?_)
  · rw [← split_mul]
    apply split_mono h h'
    intro H _
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    split
    · rename_i he
      have hl : 1/32 < score H (energy (conditional P H x)) (gen (4*m)) := by
        by_contra! hh
        exact (he.not_ge ((good hp hm zero H x hh).trans (exponential s)))
      have hb : (1:ℝ)/32 ≤ min 1 (score H (energy (conditional P H x)) (gen (4*m))) :=
        le_min (by norm_num) hl.le
      linarith
    · exact mul_nonneg (by norm_num) (le_min zero_le_one (gen_nonneg _ _ (by positivity)))
  · have hr : Real.sqrt (p*(4*m)) ≤ 3 * Real.sqrt (p*s) := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3^2)]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left ht h]
    have hf : 0 ≤ factor 192 32 := by unfold factor; positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
      (by norm_num : (0:ℝ) ≤ 32)).trans_eq ?_
    ring

end Confidence
#check Confidence.high_confidence
#print axioms Confidence.high_confidence
