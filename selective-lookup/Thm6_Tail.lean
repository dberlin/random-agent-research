module

public import Mathlib

/-!
# Theorem 6: Hoeffding's inequality in counting form

A tool for the two remaining existence statements (`BaseExists`,
`ProductsExist` in `Thm6_Core.lean`): for independent uniform choices
`ω : ι → Ω` and functions `g i : Ω → [-1, 1]`, the number of `ω` with
`∑ i, g i (ω i) ≥ ∑ i, E (g i) + s` is at most `|Ω|^|ι| exp (-s² / (2 |ι|))`
(`hoeffding_count`), and likewise for the lower tail (`hoeffding_count_lower`).
The one-coordinate bound is Hoeffding's lemma of Mathlib.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6

open Finset MeasureTheory ProbabilityTheory

noncomputable section

/-- Hoeffding's lemma for the uniform distribution on a finite type. -/
theorem expect_exp_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (hf : ∀ ω, |f ω| ≤ 1)
    (θ : ℝ) :
    (Finset.expect univ fun ω => Real.exp (θ * (f ω - Finset.expect univ f))) ≤
      Real.exp (θ ^ 2 / 2) := by
  let _ : MeasurableSpace Ω := ⊤
  have hmeas : ∀ s : Set Ω, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  set μ : Measure Ω := (Fintype.card Ω : ENNReal)⁻¹ • Measure.count with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, FunLike.coe_smul, Pi.smul_apply, Measure.count_apply (hmeas _)]
    simp [ENNReal.inv_mul_cancel]
  have hint : ∀ F : Ω → ℝ, ∫ ω, F ω ∂μ = Finset.expect univ F := by
    intro F
    rw [hμ, integral_smul_measure, integral_count, expect_eq_sum_div_card]
    simp [div_eq_inv_mul]
  have hm : AEMeasurable f μ := (measurable_from_top).aemeasurable
  have hb : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun ω => ⟨(abs_le.mp (hf ω)).1, (abs_le.mp (hf ω)).2⟩
  have H := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le θ
  unfold mgf at H
  rw [hint, hint] at H
  refine H.trans (le_of_eq ?_)
  congr 1
  have : (((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 := by
    push_cast
    rw [show (1 : ℝ) - -1 = 2 by norm_num]
    simp
  rw [this]
  ring

/-- **Hoeffding, upper tail, counting form.** -/
theorem hoeffding_count {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (g : ι → Ω → ℝ) (hg : ∀ i ω, |g i ω| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (((univ.filter fun ω : ι → Ω =>
        (∑ i, Finset.expect univ (g i)) + s ≤ ∑ i, g i (ω i)).card : ℕ) : ℝ) ≤
      (Fintype.card (ι → Ω) : ℝ) * Real.exp (-(s ^ 2) / (2 * Fintype.card ι)) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set θ : ℝ := s / n with hθ
  set m : ι → ℝ := fun i => Finset.expect univ (g i) with hmdef
  -- Markov
  have hmarkov : (((univ.filter fun ω : ι → Ω =>
        (∑ i, m i) + s ≤ ∑ i, g i (ω i)).card : ℕ) : ℝ) ≤
      ∑ ω : ι → Ω, Real.exp (-(θ * s)) * ∏ i, Real.exp (θ * (g i (ω i) - m i)) := by
    rw [card_filter]
    push_cast
    refine Finset.sum_le_sum fun ω _ => ?_
    have hpos : 0 ≤ Real.exp (-(θ * s)) * ∏ i, Real.exp (θ * (g i (ω i) - m i)) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    split_ifs with hc
    · rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.one_le_exp
      have hθ0 : 0 ≤ θ := div_nonneg hs (Nat.cast_nonneg _)
      have : (∑ i, θ * (g i (ω i) - m i)) = θ * ((∑ i, g i (ω i)) - ∑ i, m i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [this]
      nlinarith
    · exact hpos
  -- the moment generating function factorizes
  have hfac : (∑ ω : ι → Ω, ∏ i, Real.exp (θ * (g i (ω i) - m i))) =
      ∏ i, ∑ a : Ω, Real.exp (θ * (g i a - m i)) :=
    (Fintype.prod_sum fun i a => Real.exp (θ * (g i a - m i))).symm
  have hone : ∀ i, (∑ a : Ω, Real.exp (θ * (g i a - m i))) ≤
      (Fintype.card Ω : ℝ) * Real.exp (θ ^ 2 / 2) := by
    intro i
    have h := expect_exp_le (g i) (hg i) θ
    rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), card_univ] at h
    linarith
  have hprod : (∏ i, ∑ a : Ω, Real.exp (θ * (g i a - m i))) ≤
      ∏ _i : ι, (Fintype.card Ω : ℝ) * Real.exp (θ ^ 2 / 2) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => (Real.exp_pos _).le)
      fun i _ => hone i
  have hcard : (Fintype.card (ι → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun]
    push_cast
    rfl
  calc (((univ.filter fun ω : ι → Ω => (∑ i, m i) + s ≤ ∑ i, g i (ω i)).card : ℕ) : ℝ)
      ≤ Real.exp (-(θ * s)) * ∑ ω : ι → Ω, ∏ i, Real.exp (θ * (g i (ω i) - m i)) := by
        rw [Finset.mul_sum]
        exact hmarkov
    _ ≤ Real.exp (-(θ * s)) * ∏ _i : ι, (Fintype.card Ω : ℝ) * Real.exp (θ ^ 2 / 2) := by
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = (Fintype.card (ι → Ω) : ℝ) * Real.exp (-(s ^ 2) / (2 * Fintype.card ι)) := by
        rw [Finset.prod_const, card_univ, mul_pow, ← Real.exp_nat_mul, hcard, mul_left_comm,
          ← Real.exp_add]
        congr 2
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
        · simp [hθ, hn, h0]
        · have hn0 : n ≠ 0 := by
            rw [hn]
            exact_mod_cast hpos.ne'
          rw [hθ, ← hn]
          field_simp
          ring

/-- **Hoeffding, lower tail, counting form.** -/
theorem hoeffding_count_lower {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (g : ι → Ω → ℝ) (hg : ∀ i ω, |g i ω| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (((univ.filter fun ω : ι → Ω =>
        ∑ i, g i (ω i) ≤ (∑ i, Finset.expect univ (g i)) - s).card : ℕ) : ℝ) ≤
      (Fintype.card (ι → Ω) : ℝ) * Real.exp (-(s ^ 2) / (2 * Fintype.card ι)) := by
  classical
  have h := hoeffding_count (fun i ω => -g i ω) (fun i ω => by rw [abs_neg]; exact hg i ω) hs
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext ω
  simp only [mem_filter, mem_univ, true_and, Finset.sum_neg_distrib, Finset.expect_neg_distrib]
  constructor <;> intro h' <;> linarith

end

end Thm6

end SelectiveLookup
