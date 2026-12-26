module

public import LookupExact

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators

variable {p : ℕ} [NeZero p] {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def lookupCentered (f : ZMod p → ℝ) (z : ZMod p) : ℝ := (f z - 𝔼 y, f y) / 2

noncomputable def lookupCoinGap (f : ZMod p → ℝ) (δ : ℝ) : ℝ := δ * (1 - |𝔼 y, f y|) / 2

theorem lookupCentered_spec (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1)
    (hn : ∃ x y, f x ≠ f y) {δ : ℝ} (hd : 0 < δ) :
    0 < lookupCoinGap f δ ∧ (𝔼 z, lookupCentered f z) = 0 ∧
    ∀ z, |lookupCentered f z| ≤ 1 := by
  obtain ⟨x,y,hxy⟩ := hn
  have h z := abs_le.mp (hf z).le
  have hm : |𝔼 z, f z| < 1 := by
    rw [abs_lt]
    constructor
    · calc
        -1 = 𝔼 _ : ZMod p, (-1 : ℝ) := (Fintype.expect_const _).symm
        _ < 𝔼 z, f z := by
          apply expect_lt_expect (fun z _ => (h z).1)
          by_cases hx : -1 < f x
          · exact ⟨x, mem_univ _, hx⟩
          exact ⟨y, mem_univ _, by have := h x; have := h y; grind⟩
    · calc
        (𝔼 z, f z) < 𝔼 _ : ZMod p, (1 : ℝ) := by
          apply expect_lt_expect (fun z _ => (h z).2)
          by_cases hx : f x < 1
          · exact ⟨x, mem_univ _, hx⟩
          exact ⟨y, mem_univ _, by have := h x; have := h y; grind⟩
        _ = 1 := Fintype.expect_const _
  refine ⟨div_pos (mul_pos hd (sub_pos.mpr hm)) (by norm_num), ?_, ?_⟩
  · simp only [lookupCentered, ← expect_div, expect_sub_distrib, Fintype.expect_const,
      sub_self, zero_div]
  intro z
  unfold lookupCentered
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_sub (f z) (𝔼 y, f y), hf z]

private theorem coin_point (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1) (z : ZMod p)
    {δ a : ℝ} (hd : 0 < δ) (hg : 0 < lookupCoinGap f δ) (ha : 2 * δ ≤ f z * a) :
    2 * lookupCoinGap f δ ≤ lookupCentered f z * a := by
  unfold lookupCoinGap at hg ⊢
  unfold lookupCentered
  have hm : 0 < 1 - |𝔼 y, f y| := pos_of_mul_pos_right (by linarith : 0 < δ * (1 - |𝔼 y, f y|)) hd.le
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf z) with hz | hz <;> rw [hz] at ha ⊢
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (𝔼 y, f y))) (show 0 ≤ a by linarith),
      mul_nonneg hm.le (show 0 ≤ a - 2 * δ by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (neg_le_abs (𝔼 y, f y))) (show 0 ≤ -a by linarith),
      mul_nonneg hm.le (show 0 ≤ -a - 2 * δ by linarith)]

omit [NeZero p] in
private theorem coin_cap (Z : Ω → ZMod p) (g : ZMod p → ℝ) (hg : ∀ z, |g z| ≤ 1)
    (v : Ω → ℝ) (hv : ∀ x, |v x| = 1) : (𝔼 x, g (Z x) * v x) ≤ 1 := by
  calc
    _ ≤ 𝔼 _ : Ω, (1 : ℝ) := expect_le_expect fun x _ => (le_abs_self _).trans (by
      rw [abs_mul, hv, mul_one]; exact hg _)
    _ = 1 := Fintype.expect_const _

private theorem coin_majorant {γ C w W : ℝ} (hg : 0 < γ) (h1 : γ ≤ 1)
    (hw : 0 ≤ w) (hW : 0 ≤ W) (hz : W = 0 → w = 0) (hc : C ≤ 1)
    (bad : γ ≤ C → W < w * γ) : C ≤ γ + ((1 - γ) * γ / W) * w := by
  by_cases h : γ ≤ C
  · have h' := bad h
    have hp : 0 < W := hW.lt_of_ne (by intro e; rw [hz e.symm, zero_mul] at h'; linarith)
    have hm := mul_le_mul_of_nonneg_left h'.le (sub_nonneg.mpr h1)
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hc hW]
  exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (mul_nonneg (sub_nonneg.mpr h1) hg.le) hW) hw))

private theorem coin_contra {γ W : ℝ} (hg : 0 < γ) (hW : 0 ≤ W)
    (h : 2 * γ ≤ γ + ((1 - γ) * γ / W) * W) : False := by
  rcases hW.eq_or_lt with e | e
  · rw [← e, mul_zero] at h; linarith
  rw [div_mul_cancel₀ _ e.ne'] at h
  nlinarith

/-- Fix a positive-mass seed, simultaneously preserving correlation and controlling cost. -/
theorem lookupCoins [Fintype ι] (Z : Ω → ZMod p) (f : ZMod p → ℝ)
    (hf : ∀ z, |f z| = 1) (hn : ∃ x y, f x ≠ f y) {δ : ℝ} (hd : 0 < δ)
    (V : ι → Ω → ℝ) (hv : ∀ i x, |V i x| = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (err : ∀ x, (∑ i, q i * (if V i x = f (Z x) then 0 else 1)) ≤ 1 / 2 - δ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i, 0 < q i ∧ lookupCoinGap f δ ≤ (𝔼 x, lookupCentered f (Z x) * V i x) ∧
      w i * lookupCoinGap f δ ≤ ∑ j, q j * w j := by
  obtain ⟨hg, -, hb⟩ := lookupCentered_spec f hf hn hd
  let γ := lookupCoinGap f δ
  let C i := 𝔼 x, lookupCentered f (Z x) * V i x
  let W := ∑ i, q i * w i
  have hW : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (hq i) (hw i)
  have hc i : C i ≤ 1 := coin_cap Z _ hb _ (hv i)
  have low : 2 * γ ≤ ∑ i, q i * C i := by
    simp only [C, mul_expect, ← expect_sum_comm]
    calc
      _ = 𝔼 _ : Ω, 2 * γ := (Fintype.expect_const _).symm
      _ ≤ _ := by
        apply expect_le_expect
        intro x _
        simp_rw [mul_left_comm (q _) (lookupCentered f (Z x)), ← mul_sum]
        apply coin_point f hf _ hd hg
        have e : f (Z x) * (∑ i, q i * V i x) =
            ∑ i, (q i - 2 * (q i * (if V i x = f (Z x) then 0 else 1))) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rcases (abs_eq zero_le_one).mp (hf (Z x)) with a | a <;>
            rcases (abs_eq zero_le_one).mp (hv i x) with b | b <;> norm_num [a,b] <;> ring
        rw [e, sum_sub_distrib, hq1, ← mul_sum]
        linarith [err x]
  have h1 : γ ≤ 1 := by
    have h : (∑ i, q i * C i) ≤ ∑ i, q i := sum_le_sum fun i _ => mul_le_of_le_one_right (hq i) (hc i)
    linarith
  by_contra! bad
  apply coin_contra hg hW
  refine low.trans ?_
  calc
    _ ≤ ∑ i, q i * (γ + ((1 - γ) * γ / W) * w i) := by
      apply sum_le_sum
      intro i _
      rcases (hq i).eq_or_lt with e | e
      · simp [← e]
      apply mul_le_mul_of_nonneg_left _ e.le
      refine coin_majorant hg h1 (hw i) hW ?_ (hc i) (bad i e)
      intro hz
      have h : q i * w i ≤ W := single_le_sum (f := fun j => q j * w j)
        (fun j _ => mul_nonneg (hq j) (hw j)) (mem_univ i)
      exact le_antisymm (le_of_mul_le_mul_left (by simpa [hz] using h : q i * w i ≤ q i * 0) e) (hw i)
    _ = _ := by
      simp_rw [mul_add, mul_left_comm (q _) ((1 - γ) * γ / W), sum_add_distrib,
        ← sum_mul, ← mul_sum, hq1, one_mul]
      rfl

open MeasureTheory

/-- Arbitrary probability space of coins; only the error events need be measurable. -/
theorem lookupCoinsIntegral [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (Z : Ω → ZMod p) (f : ZMod p → ℝ) (hf : ∀ z, |f z| = 1)
    (hn : ∃ x y, f x ≠ f y) {δ : ℝ} (hd : 0 < δ)
    (V : ι → Ω → ℝ) (hv : ∀ i x, |V i x| = 1)
    (hm : ∀ x, MeasurableSet {i | V i x ≠ f (Z x)})
    (err : ∀ x, μ.real {i | V i x ≠ f (Z x)} ≤ 1 / 2 - δ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwi : Integrable w μ) :
    ∃ i, lookupCoinGap f δ ≤ (𝔼 x, lookupCentered f (Z x) * V i x) ∧
      w i * lookupCoinGap f δ ≤ ∫ j, w j ∂μ := by
  obtain ⟨hg, -, hb⟩ := lookupCentered_spec f hf hn hd
  let γ := lookupCoinGap f δ
  let C i := 𝔼 x, lookupCentered f (Z x) * V i x
  let W := ∫ i, w i ∂μ
  have hW : 0 ≤ W := integral_nonneg hw
  have hc i : C i ≤ 1 := coin_cap Z _ hb _ (hv i)
  have hV (x : Ω) : Integrable (fun i => V i x) μ ∧
      2 * δ ≤ f (Z x) * ∫ i, V i x ∂μ := by
    let S := {i | V i x ≠ f (Z x)}
    have e : (fun i => V i x) = fun i => f (Z x) - S.indicator (fun _ => 2 * f (Z x)) i := by
      funext i
      rcases (abs_eq zero_le_one).mp (hf (Z x)) with a | a <;>
        rcases (abs_eq zero_le_one).mp (hv i x) with b | b <;>
        norm_num [Set.indicator, S, a, b]
    have hi := (integrable_const (μ := μ) (2 * f (Z x))).indicator (hm x)
    rw [e]
    refine ⟨(integrable_const _).sub hi, ?_⟩
    rw [integral_sub (integrable_const _) hi, integral_const, integral_indicator_const _ (hm x)]
    simp only [probReal_univ, smul_eq_mul]
    have hx := err x
    rcases (abs_eq zero_le_one).mp (hf (Z x)) with a | a <;> rw [a] at hx ⊢ <;> linarith
  have hi (x : Ω) (_ : x ∈ univ) := (hV x).1.const_mul (lookupCentered f (Z x))
  have hci : Integrable C μ := by
    simp only [C, expect_eq_sum_div_card]
    exact (integrable_finsetSum univ hi).div_const _
  have low : 2 * γ ≤ ∫ i, C i ∂μ := by
    simp only [C, expect_eq_sum_div_card, integral_div, integral_finsetSum univ hi,
      integral_const_mul]
    rw [← expect_eq_sum_div_card]
    calc
      _ = 𝔼 _ : Ω, 2 * γ := (Fintype.expect_const _).symm
      _ ≤ _ := expect_le_expect fun x _ => coin_point f hf _ hd hg (hV x).2
  have h1 : γ ≤ 1 := by
    have h := integral_mono hci (integrable_const 1) hc
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith
  by_contra! bad
  have hz : ∀ᵐ i ∂μ, W = 0 → w i = 0 := by
    by_cases e : W = 0
    · filter_upwards [(integral_eq_zero_iff_of_nonneg hw hwi).mp e] with i h using fun _ => h
    exact Filter.Eventually.of_forall fun _ h => (e h).elim
  apply coin_contra hg hW
  refine low.trans ?_
  let k := (1 - γ) * γ / W
  calc
    _ ≤ ∫ i, γ + k * w i ∂μ := by
      apply integral_mono_ae hci ((integrable_const γ).add (hwi.const_mul k))
      filter_upwards [hz] with i h using coin_majorant hg h1 (hw i) hW h (hc i) (bad i)
    _ = _ := by
      rw [integral_add (integrable_const _) (hwi.const_mul k), integral_const,
        probReal_univ, one_smul, integral_const_mul]

end PrimeLookup
