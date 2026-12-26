module

public import LookupScale

@[expose] public section

namespace PrimeLookup

open Filter Finset
open scoped BigOperators Topology

variable {p : ℕ}

/-- Uniform mean with `B` independent addresses into one shared Boolean table. -/
noncomputable def lookupMean (f : ZMod p → ℝ) (b B : ℕ) : ℝ :=
  𝔼 w : ((Fin b → Bool) → Bool) × (Fin B → Fin b → Bool),
    f (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0)

variable [NeZero p]

/-- Center the residue predicate and test it against the constant row. There is
only one possible row, so only the orientation bit enters the row estimate. -/
theorem lookupMean_sub_le (f : ZMod p → ℝ) (b B : ℕ) :
    let g := fun z => f z - 𝔼 x, f x
    |lookupMean f b B - 𝔼 x, f x| ≤ lookupDecay p B * (2 * ‖g‖) +
      lookupGradientCap p * ‖g‖ * Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b) := by
  intro g
  let V := fun (_ : (Fin b → Bool) → Bool) (_ : Fin B → Fin b → Bool) => (1 : ℝ)
  have hrow (i : Fin B) : lookupRow id V i ≤ Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b) := by
    have h := lookupRow_le_of_mean_log V (fun _ _ => abs_one) i (H := 0)
      (by simp [lookupRowCount, V, image_const univ_nonempty])
    simpa only [add_zero, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] using h
  have h := lookupCorrelation_uniform_le g univ.toList univ.nodup_toList id V
    (fun _ _ => abs_one.le) (fun _ _ => 0) (fun _ _ _ _ _ => rfl) (fun i _ => hrow i)
  have hg : (𝔼 x, g x) = 0 := by
    rw [show g = (fun z => f z - 𝔼 x, f x) from rfl, expect_sub_distrib,
      Fintype.expect_const, sub_self]
  have hs := lookupStep_norm_le g B
  rw [hg, abs_zero, zero_add] at hs
  rw [length_toList, card_univ, Fintype.card_fin] at h
  refine le_trans ?_ (add_le_add hs (mul_le_mul_of_nonneg_right
    (lookupGradient_sum_le g B) (Real.sqrt_nonneg _)))
  simpa only [g, lookupMean, V, lookupSum, sum_map_toList, id_eq, Function.comp_apply,
    zero_add, mul_one, expect_sub_distrib, Fintype.expect_const] using h

/-- Both the number of addresses and the table size can grow arbitrarily slowly
relative to each other. The predicate need not be sign-valued. -/
theorem lookupMean_tendsto_of_blocks (f : ZMod p → ℝ) {B : ℕ → ℕ}
    (hB : Tendsto B atTop atTop) :
    Tendsto (fun b => lookupMean f b (B b)) atTop (𝓝 (𝔼 z, f z)) := by
  let g := fun z => f z - 𝔼 x, f x
  have hrow := (tendsto_const_nhds (x := 2 * Real.log 2) |>.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).sqrt
  have h := (((lookupDecay_tendsto p).comp hB).mul_const (2 * ‖g‖)).add
    (hrow.const_mul (lookupGradientCap p * ‖g‖))
  rw [Real.sqrt_zero, zero_mul, mul_zero, add_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun b => by
    rw [Real.norm_eq_abs]
    exact lookupMean_sub_le f b (B b)) h

/-- Uniform lookup bias on the exact odd block schedule of Theorem 1. -/
theorem lookupMean_tendsto (f : ZMod p → ℝ) :
    Tendsto (fun b => lookupMean f b (lookupBlocks b)) atTop (𝓝 (𝔼 z, f z)) :=
  lookupMean_tendsto_of_blocks f lookupBlocks_tendsto

/-- Uniform agreement with a constant, minus one half. -/
noncomputable def lookupConstantAdvantage (f : ZMod p → ℝ) (b : ℕ) (c : ℝ) : ℝ :=
  (𝔼 w : ((Fin b → Bool) → Bool) × (Fin (lookupBlocks b) → Fin b → Bool),
    if f (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) = c then (1 : ℝ) else 0) - 1 / 2

omit [NeZero p] in
/-- Taking the better of the two constant signs gives half the absolute finite bias. -/
theorem bestConstantAdvantage_eq (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1) (b : ℕ) :
    max (lookupConstantAdvantage f b 1) (lookupConstantAdvantage f b (-1)) =
      |lookupMean f b (lookupBlocks b)| / 2 := by
  have hc (c : ℝ) (hc : |c| = 1) : lookupConstantAdvantage f b c =
      c * lookupMean f b (lookupBlocks b) / 2 := by
    have he (z : ZMod p) : (if f z = c then (1 : ℝ) else 0) = 1 / 2 + c * f z / 2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hf z) with h | h <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl <;> norm_num [h]
    simp only [lookupConstantAdvantage, lookupMean, he, expect_add_distrib,
      Fintype.expect_const, ← expect_div, ← mul_expect, add_sub_cancel_left]
  rw [hc 1 abs_one, hc (-1) (by norm_num), one_mul, neg_one_mul, neg_div,
    ← abs_eq_max_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The optimal constant predictor attains the limiting threshold under uniform inputs. -/
theorem bestConstantAdvantage_tendsto (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1) :
    Tendsto (fun b => max (lookupConstantAdvantage f b 1) (lookupConstantAdvantage f b (-1)))
      atTop (𝓝 (|𝔼 z, f z| / 2)) := by
  simp only [bestConstantAdvantage_eq f hf]
  exact (lookupMean_tendsto f).abs.div_const 2

end PrimeLookup
