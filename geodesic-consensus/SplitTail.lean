module

public import SplitMoments
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

/-- Sum an even-moment recursion directly on a finite population. -/
private theorem exp_sum {α : Type} (T : Finset α) (D : α → ℝ) {C s : ℝ}
    (hs : 0 ≤ s) (scale : s * C ≤ 1/2)
    (step : ∀ n : ℕ, 2 * (∑ x ∈ T, D x ^ (2*(n+1))) ≤
      (2*(n:ℝ)+1) * C * (∑ x ∈ T, D x ^ (2*n))) :
    (∑ x ∈ T, Real.exp (s * D x ^ 2)) ≤ 2 * T.card := by
  have series (x : α) (_ : x ∈ T) : HasSum
      (fun n : ℕ => (s * D x ^ 2)^n / n.factorial) (Real.exp (s * D x ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have geo : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  refine hasSum_le ?_ (hasSum_sum series) (geo.mul_right (T.card : ℝ))
  intro n
  simp only [mul_pow,← pow_mul,← sum_div,← mul_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    let M := ∑ x ∈ T, D x ^ (2*n)
    have hM : 0 ≤ M := sum_nonneg fun x _ => (even_two_mul n).pow_nonneg _
    have ratio : s * (∑ x ∈ T, D x ^ (2*(n+1))) ≤ (n+1 : ℝ) * (1/2) * M := by
      have a := mul_le_mul_of_nonneg_left (step n) hs
      have b := mul_le_mul_of_nonneg_right scale (mul_nonneg (show (0:ℝ) ≤ 2*n+1 by positivity) hM)
      change s * (2 * _) ≤ (s * ((2*(n:ℝ)+1) * C * M)) at a
      linarith only [a,b,hM]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ s,pow_succ (1/2 : ℝ)]
    have fact : (0 : ℝ) < n.factorial := by positivity
    have old := (div_le_iff₀ fact).mp ih
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (n+1 : ℝ) * n.factorial)).mpr
    change s^n * M ≤ _ at old
    linarith only [mul_le_mul_of_nonneg_left ratio (pow_nonneg hs n),
      mul_le_mul_of_nonneg_left old (show (0:ℝ) ≤ (n+1 : ℝ) * (1/2) by positivity)]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- On a uniform nontrivial split the binary variation has exponential
square moment at most two, including monochromatic populations. -/
theorem exp_variation (R : Finset I) {k : ℕ} (hk : 0 < k) (lt : k < Fintype.card I) :
    layerMean k (fun x => Real.exp ((min k (Fintype.card I - k) : ℕ) * (variation R k x)^2 / 4)) ≤ 2 := by
  let q : ℝ := Fintype.card I
  let a : ℝ := k
  let b := q - a
  let h : ℝ := (min k (Fintype.card I - k) : ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := sub_pos.mpr (by unfold q a; exact_mod_cast lt)
  have left : h ≤ a := by unfold h a; exact_mod_cast min_le_left k (Fintype.card I - k)
  have right : h ≤ b := by
    have u := Nat.cast_le (α := ℝ) |>.mpr (min_le_right k (Fintype.card I - k))
    rw [Nat.cast_sub lt.le] at u; exact u
  let s := h / (4 * (a*b)^2)
  have hs : 0 ≤ s := by unfold s h; positivity
  have scale : s * (q * (a*b)) ≤ 1/2 := by
    have bound : h*q ≤ 2*(a*b) := by
      rw [show q = a + b by unfold b; ring]
      linarith only [mul_le_mul_of_nonneg_right left hb.le,mul_le_mul_of_nonneg_right right ha.le]
    unfold s; rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4 * (a*b)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_right bound (mul_pos ha hb).le]
  have bound := exp_sum (layer I k) (fun x => drift R k (red R x)) hs scale (by
    intro n; rw [← mul_assoc (2*(n:ℝ)+1) q (a*b)]; exact moment_step R k n)
  have size : 0 < ((layer I k).card : ℝ) := by
    rw [layer_count]; exact_mod_cast Nat.choose_pos lt.le
  unfold layerMean
  apply (div_le_iff₀ size).mpr
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) bound
  apply congrArg Real.exp
  unfold variation s h b a drift q
  rw [div_pow,sq_abs]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end GeodesicConsensus.Split
