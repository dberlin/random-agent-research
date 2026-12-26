module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Unconditional Improvements for k-Clique Counting via Rectangular Matrix Multiplication
# and the AMS13 Midpoint-Batch Parallelogram Identity

This file formalizes the core exponent-saving inequalities for Theorem 1 (`k = 3K + 2 ≥ 5`,
including the `k = 5` matching-splitting refinement), Theorem 2 (`k = 3K + 1 ≥ 7`), and the
Euclidean parallelogram-law cross-pair identity underlying the AMS13 batch-membership step.
-/

namespace CliqueCountingUnconditional

/-! ## Section 1: Theorem 1 (`k = 3K + 2 ≥ 8`) Unconditional Savings -/

/-- **Theorem 1 Main-Term Unconditional Saving.**
Even when `ω = 2`, the main term `7 / 6 + K * ω` achieves an unconditional `1 / 6` saving
below the rectangular matrix multiplication exponent `ωRect = ω(K + 1, K, K + 1)`. -/
theorem thm1_main_term_saving (K : ℕ) (_hK : 2 ≤ K) (ω ωRect : ℝ)
    (hω : 2 ≤ ω) (hRect : (3 * (K : ℝ) + 2) * ω ≤ 3 * ωRect) :
    7 / 6 + (K : ℝ) * ω ≤ ωRect - 1 / 6 := by
  linarith

/-- **Theorem 1 Step-1 Sub-Tensor Mode Bound.**
For all `K ≥ 2`, `K + 1 ≤ K ^ 2`, justifying the tensor embedding
`⟨N^(K(K+1)), N^(K+1), N^(K(K+1))⟩ ≤ ⟨N^(K+1), N^K, N^(K+1)⟩^(⊗ K)`. -/
theorem thm1_subtensor_mode (K : ℕ) (hK : 2 ≤ K) : K + 1 ≤ K ^ 2 := by
  nlinarith

/-- **Theorem 1 Step-1 Unconditional Saving.**
Given `2K + 2 ≤ ωRect` and the Kronecker sub-tensor bound `(K + 1) * ωK1K ≤ K * ωRect`,
Step 1 runs in exponent `2 - η + ωK1K ≤ ωRect - η`. -/
theorem thm1_step1_saving (K : ℕ) (_hK : 2 ≤ K) (η ωRect ωK1K : ℝ)
    (_hη : 0 < η) (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect)
    (hSub : ((K : ℝ) + 1) * ωK1K ≤ (K : ℝ) * ωRect) :
    2 - η + ωK1K ≤ ωRect - η := by
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hmul : ((K : ℝ) + 1) * (2 + ωK1K) ≤ ((K : ℝ) + 1) * ωRect := by
    linarith
  have hle : 2 + ωK1K ≤ ωRect := le_of_mul_le_mul_left hmul hK1
  linarith

/-- **Theorem 1 Step-2 Rectangular Block-Scaling Identity.**
Exact exponent decomposition for block-scaled rectangular multiplication with parameter `τ`. -/
theorem thm1_step2_mult_identity (K : ℕ) (η τ : ℝ) :
    (2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) * (τ - (2 * (K : ℝ) + 1)) =
      τ - (η / ((K : ℝ) + 1)) * (τ - (2 * (K : ℝ) + 1)) := by
  ring

/-- **Theorem 1 Step-2 Multiplication Saving.**
Whenever `2K + 2 < τ` and `η > 0`, the block-scaled multiplication exponent is strictly
less than `τ - η / (K + 1)`. -/
theorem thm1_step2_mult_saving (K : ℕ) (_hK : 2 ≤ K) (η τ : ℝ)
    (hη : 0 < η) (hτ : 2 * (K : ℝ) + 2 < τ) :
    (2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) * (τ - (2 * (K : ℝ) + 1)) <
      τ - η / ((K : ℝ) + 1) := by
  rw [thm1_step2_mult_identity]
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hfrac : 0 < η / ((K : ℝ) + 1) := div_pos hη hK1
  have hgt : 1 < τ - (2 * (K : ℝ) + 1) := by linarith
  have hprod : η / ((K : ℝ) + 1) * 1 < η / ((K : ℝ) + 1) * (τ - (2 * (K : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left hgt hfrac
  linarith

/-- **Theorem 1 Step-2 Choice of `τ`.**
Setting `τ = ωRect + η / (2(K + 1))` with `2K + 2 ≤ ωRect` and `η > 0` yields `2K + 2 < τ`
and `τ - η / (K + 1) = ωRect - η / (2(K + 1))`. -/
theorem thm1_step2_tau_choice (K : ℕ) (η ωRect : ℝ)
    (hη : 0 < η) (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect) :
    let τ := ωRect + η / (2 * ((K : ℝ) + 1))
    2 * (K : ℝ) + 2 < τ ∧ τ - η / ((K : ℝ) + 1) = ωRect - η / (2 * ((K : ℝ) + 1)) := by
  intro τ
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hpos : 0 < η / (2 * ((K : ℝ) + 1)) := div_pos hη (by linarith)
  constructor
  · dsimp only [τ]
    linarith
  · dsimp only [τ]
    field_simp
    ring

/-- **Theorem 1 Step-2 Output Addition Bound.**
The output-addition exponent in Step 2 satisfies
`(2K + 1) + (1 - η / (K + 1)) = 2K + 2 - η / (K + 1) ≤ ωRect - η / (K + 1)`. -/
theorem thm1_step2_add_bound (K : ℕ) (η ωRect : ℝ)
    (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect) :
    (2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) = 2 * (K : ℝ) + 2 - η / ((K : ℝ) + 1) ∧
      2 * (K : ℝ) + 2 - η / ((K : ℝ) + 1) ≤ ωRect - η / ((K : ℝ) + 1) := by
  constructor
  · ring
  · linarith

/-- **Theorem 1 Step-2 Combined Bounds.**
At `τ = ωRect + η / (2(K + 1))`, both the Step-2 multiplication exponent and the Step-2
output-addition exponent save at least `η / (2(K + 1))` below `ωRect`. -/
theorem thm1_step2_all_bounds (K : ℕ) (hK : 2 ≤ K) (η ωRect : ℝ)
    (hη : 0 < η) (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect) :
    let τ := ωRect + η / (2 * ((K : ℝ) + 1))
    ((2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) * (τ - (2 * (K : ℝ) + 1)) <
        ωRect - η / (2 * ((K : ℝ) + 1))) ∧
      ((2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) ≤
        ωRect - η / ((K : ℝ) + 1)) := by
  intro τ
  have hchoice := thm1_step2_tau_choice K η ωRect hη hTriv
  have hmult := thm1_step2_mult_saving K hK η τ hη hchoice.1
  have hadd := thm1_step2_add_bound K η ωRect hTriv
  refine ⟨?_, ?_⟩
  · linarith [hchoice.2]
  · linarith [hadd.1, hadd.2]

/-- **Theorem 1 Step-3 Bound.**
Step 3 runs in exponent `2K + 2 - η ≤ ωRect - η`. -/
theorem thm1_step3_bound (K : ℕ) (η ωRect : ℝ)
    (_hη : 0 < η) (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect) :
    2 * (K : ℝ) + 2 - η ≤ ωRect - η := by
  linarith

/-- **Theorem 1 Overall Unconditional Saving Summary.**
All four runtime exponents of Theorem 1 (main term, Step 1, Step 2 mult & add, Step 3)
are simultaneously strictly below `ωRect` by at least `min (1 / 6) (η / (2(K + 1))) > 0`. -/
theorem thm1_overall_unconditional_saving (K : ℕ) (hK : 2 ≤ K) (η ω ωRect ωK1K : ℝ)
    (hη : 0 < η) (hω : 2 ≤ ω)
    (hRect : (3 * (K : ℝ) + 2) * ω ≤ 3 * ωRect)
    (hTriv : 2 * (K : ℝ) + 2 ≤ ωRect)
    (hSub : ((K : ℝ) + 1) * ωK1K ≤ (K : ℝ) * ωRect) :
    let ε := min (1 / 6) (η / (2 * ((K : ℝ) + 1)))
    let τ := ωRect + η / (2 * ((K : ℝ) + 1))
    0 < ε ∧
      7 / 6 + (K : ℝ) * ω ≤ ωRect - ε ∧
      2 - η + ωK1K ≤ ωRect - ε ∧
      (2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) * (τ - (2 * (K : ℝ) + 1)) ≤ ωRect - ε ∧
      (2 * (K : ℝ) + 1) + (1 - η / ((K : ℝ) + 1)) ≤ ωRect - ε ∧
      2 * (K : ℝ) + 2 - η ≤ ωRect - ε := by
  intro ε τ
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hhalf : 0 < η / (2 * ((K : ℝ) + 1)) := div_pos hη (by linarith)
  have hε_pos : 0 < ε := lt_min (by norm_num) hhalf
  have hε_le_sixth : ε ≤ 1 / 6 := min_le_left _ _
  have hε_le_half : ε ≤ η / (2 * ((K : ℝ) + 1)) := min_le_right _ _
  have hhalf_le_full : η / (2 * ((K : ℝ) + 1)) ≤ η / ((K : ℝ) + 1) := by
    have : 2 * ((K : ℝ) + 1) ≥ (K : ℝ) + 1 := by linarith
    exact div_le_div_of_nonneg_left (le_of_lt hη) hK1 this
  have hfull_le_eta : η / ((K : ℝ) + 1) ≤ η := by
    have hge1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
    exact div_le_self (le_of_lt hη) hge1
  have hmain := thm1_main_term_saving K hK ω ωRect hω hRect
  have hstep1 := thm1_step1_saving K hK η ωRect ωK1K hη hTriv hSub
  have hstep2 := thm1_step2_all_bounds K hK η ωRect hη hTriv
  have hstep3 := thm1_step3_bound K η ωRect hη hTriv
  refine ⟨hε_pos, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [hstep2.1]
  · linarith [hstep2.2]
  · linarith

/-! ## Section 1b: Theorem 1 Extension to `k = 5` (`K = 1`) via Matching-Splitting -/

/-- **Five-Clique Main-Term Unconditional Saving.**
After splitting every induced matching into pieces of at most `⌈n^(9/20)⌉` edges,
the main term has exponent `31 / 20 + ω`. Since `τ = ω(2, 2, 1)` satisfies `4 ≤ τ`
and `5 * ω ≤ 3 * τ`, this saves at least `1 / 20` unconditionally for every `ω`. -/
theorem k5_main_term_saving (ω τ : ℝ) (hTriv : 4 ≤ τ) (hCyc : 5 * ω ≤ 3 * τ) :
    31 / 20 + ω ≤ τ - 1 / 20 := by
  linarith

/-- **Five-Clique Step-1 Unconditional Saving.**
Chunking each Step-1 correction product's inner dimension into blocks of size `⌈√n⌉`
gives `O(n^(2 - η))` blocks, each costing `n^(τ / 2 + o(1))` by homogeneity.
Since `4 ≤ τ`, the total Step-1 exponent `(2 - η) + τ / 2` is at most `τ - η`. -/
theorem k5_step1_saving (η τ : ℝ) (_hη : 0 < η) (hTriv : 4 ≤ τ) :
    (2 - η) + τ / 2 ≤ τ - η := by
  linarith

/-- **Five-Clique Step-1 Block-Count Exponent.**
Since `∑ t_uv ≤ n^(49/20)` and each chunk has size `⌈√n⌉`, the excess blocks contribute
at most `n^(39/20) ≤ n^(2 - η)` whenever `0 < η ≤ 1 / 20`. -/
theorem k5_block_count_exponent (η : ℝ) (_hη : 0 < η) (hη_le : η ≤ 1 / 20) :
    39 / 20 ≤ 2 - η := by
  linarith

/-- **Five-Clique Overall Unconditional Saving Summary.**
All stages of the matching-splitting `k = 5` (`K = 1`) algorithm (block-count bound,
main term, Step 1, Step 2 multiplication & addition, and Step 3) save at least
`min (1 / 20) (η / 4) > 0` below `τ = ω(2, 2, 1)`. -/
theorem k5_overall_saving (η ω τ : ℝ) (hη : 0 < η) (hη_le : η ≤ 1 / 20)
    (hTriv : 4 ≤ τ) (hCyc : 5 * ω ≤ 3 * τ) :
    let ε := min (1 / 20) (η / 4)
    let τAlg := τ + η / 4
    0 < ε ∧
      39 / 20 ≤ 2 - η ∧
      31 / 20 + ω ≤ τ - ε ∧
      (2 - η) + τ / 2 ≤ τ - ε ∧
      3 + (1 - η / 2) * (τAlg - 3) ≤ τ - ε ∧
      3 + (1 - η / 2) ≤ τ - ε ∧
      4 - η ≤ τ - ε := by
  intro ε τAlg
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_main : ε ≤ 1 / 20 := min_le_left _ _
  have hε_le_q : ε ≤ η / 4 := min_le_right _ _
  have hblock := k5_block_count_exponent η hη hη_le
  have hmain := k5_main_term_saving ω τ hTriv hCyc
  have hstep1 := k5_step1_saving η τ hη hTriv
  have hstep2_mult : 3 + (1 - η / 2) * (τAlg - 3) ≤ τ - η / 4 := by
    dsimp only [τAlg]
    have hgt : 1 ≤ τ - 3 + η / 4 := by linarith
    have hprod : (η / 2) * 1 ≤ (η / 2) * (τ - 3 + η / 4) := by nlinarith
    nlinarith
  refine ⟨hε_pos, hblock, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-! ## Section 2: Theorem 2 (`k = 3K + 1 ≥ 7`) Kronecker Inequality & All-Step Savings -/

/-- **Theorem 2 Main-Term Kronecker Saving.**
From the Kronecker bound `K * ωSmall ≤ (K + 1) + (K - 1) * ωRect`, the main term
`1 + δ + ωSmall` achieves saving `(ωRect - (2K + 1)) / K - δ` below `ωRect`. -/
theorem thm2_main_saving (K : ℕ) (hK : 2 ≤ K) (δ ωSmall ωRect : ℝ)
    (hKron : (K : ℝ) * ωSmall ≤ ((K : ℝ) + 1) + ((K : ℝ) - 1) * ωRect) :
    1 + δ + ωSmall ≤ ωRect - ((ωRect - (2 * (K : ℝ) + 1)) / (K : ℝ) - δ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hmul : (K : ℝ) * (1 + δ + ωSmall) ≤
      (K : ℝ) * (ωRect - ((ωRect - (2 * (K : ℝ) + 1)) / (K : ℝ) - δ)) := by
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have hsimp :
        (K : ℝ) * (ωRect - ((ωRect - (2 * (K : ℝ) + 1)) / (K : ℝ) - δ)) =
          ((K : ℝ) - 1) * ωRect + (2 * (K : ℝ) + 1) + (K : ℝ) * δ := by
      field_simp
      ring
    rw [hsimp]
    linarith
  exact le_of_mul_le_mul_left hmul hKpos

/-- **Theorem 2 Step-1 Schoolbook Bound.**
Schoolbook Step 1 runs in exponent `2K + 1 - η ≤ ωRect - η` whenever `2K + 1 ≤ ωRect`. -/
theorem thm2_step1_schoolbook (K : ℕ) (η ωRect : ℝ)
    (_hη : 0 < η) (hTriv : 2 * (K : ℝ) + 1 ≤ ωRect) :
    2 * (K : ℝ) + 1 - η ≤ ωRect - η := by
  linarith

/-- **Theorem 2 Step-2 Block-Scaling Identity.**
Exact exponent identity for the Step-2 rectangular block multiplication in Theorem 2. -/
theorem thm2_step2_saving (K : ℕ) (η τ : ℝ) :
    (2 * (K : ℝ) + 1) + (1 - η / (K : ℝ)) * (τ - (2 * (K : ℝ) + 1)) =
      τ - (η / (K : ℝ)) * (τ - (2 * (K : ℝ) + 1)) := by
  ring

/-- **Theorem 2 Step-2 Strict Saving.**
Whenever `2K + 1 < ωRect` and `η > 0`, choosing
`τ = ωRect + (η / (2K)) * (ωRect - (2K + 1))` gives a strict saving
`(η / (2K)) * (ωRect - (2K + 1)) > 0` below `ωRect`. -/
theorem thm2_step2_strict_saving (K : ℕ) (hK : 2 ≤ K) (η ωRect : ℝ)
    (hη : 0 < η) (hStrict : 2 * (K : ℝ) + 1 < ωRect) :
    let gap := ωRect - (2 * (K : ℝ) + 1)
    let τ := ωRect + (η / (2 * (K : ℝ))) * gap
    (2 * (K : ℝ) + 1) + (1 - η / (K : ℝ)) * (τ - (2 * (K : ℝ) + 1)) <
      ωRect - (η / (2 * (K : ℝ))) * gap := by
  intro gap τ
  rw [thm2_step2_saving]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hgap : 0 < gap := by
    dsimp only [gap]
    linarith
  have hcoef : 0 < η / (2 * (K : ℝ)) := div_pos hη (by linarith)
  have hcoef2 : 0 < η / (K : ℝ) := div_pos hη hKpos
  have hτ_gt : gap < τ - (2 * (K : ℝ) + 1) := by
    dsimp only [τ, gap]
    nlinarith
  have hmul : (η / (K : ℝ)) * gap < (η / (K : ℝ)) * (τ - (2 * (K : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left hτ_gt hcoef2
  have heq : τ - (η / (K : ℝ)) * gap = ωRect - (η / (2 * (K : ℝ))) * gap := by
    dsimp only [τ]
    field_simp
    ring
  linarith

/-- **Theorem 2 Sufficient Condition `ω > 15 / 7`.**
For every `K ≥ 2`, if `15 / 7 < ω` and `(3K + 1) * ω ≤ 3 * ωRect`, then `2K + 1 < ωRect`.
This is sharp at `K = 2` (`k = 7`), where `(6K + 3) / (3K + 1) = 15 / 7`. -/
theorem thm2_omega_15_7_sufficient (K : ℕ) (hK : 2 ≤ K) (ω ωRect : ℝ)
    (hω : 15 / 7 < ω) (hRect : (3 * (K : ℝ) + 1) * ω ≤ 3 * ωRect) :
    2 * (K : ℝ) + 1 < ωRect := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpos : (0 : ℝ) < 3 * (K : ℝ) + 1 := by linarith
  have h1 : (3 * (K : ℝ) + 1) * (15 / 7) < (3 * (K : ℝ) + 1) * ω :=
    mul_lt_mul_of_pos_left hω hpos
  have h2 : 3 * (2 * (K : ℝ) + 1) ≤ (3 * (K : ℝ) + 1) * (15 / 7) := by
    linarith
  linarith

/-! ## Section 3: AMS13 Parallelogram-Law Cross-Pair Identity -/

section Parallelogram

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **General Parallelogram-Law Cross-Pair Identity.**
In any real inner product space, for any four vectors `u₁, v₁, u₂, v₂`,
`2 * (‖u₁ - v₁‖² + ‖u₂ - v₂‖²) = ‖(u₁ - v₂) + (u₂ - v₁)‖² + ‖(u₁ - u₂) - (v₁ - v₂)‖²`. -/
theorem parallelogram_cross_pair (u₁ v₁ u₂ v₂ : E) :
    2 * (‖u₁ - v₁‖ ^ 2 + ‖u₂ - v₂‖ ^ 2) =
      ‖(u₁ - v₂) + (u₂ - v₁)‖ ^ 2 + ‖(u₁ - u₂) - (v₁ - v₂)‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ (u₁ - v₁) (u₂ - v₂)
  have hsum : (u₁ - v₁) + (u₂ - v₂) = (u₁ - v₂) + (u₂ - v₁) := by abel
  have hdiff : (u₁ - v₁) - (u₂ - v₂) = (u₁ - u₂) - (v₁ - v₂) := by abel
  rw [hsum, hdiff] at hpar
  nlinarith

/-- **AMS13 Midpoint-Batch Cross-Pair Identity.**
When two pairs `(u₁, v₁)` and `(u₂, v₂)` share the same midpoint sum `u₁ + v₁ = u₂ + v₂`,
the cross-pair difference vectors are equal (`u₁ - v₂ = u₂ - v₁`) and satisfy the exact
parallelogram identity
`‖u₁ - v₂‖² + ‖u₂ - v₁‖² = ‖u₁ - v₁‖² + ‖u₂ - v₂‖² - 2 * ‖u₁ - u₂‖²`. -/
theorem ams13_midpoint_cross_pair_identity (u₁ v₁ u₂ v₂ : E)
    (hmid : u₁ + v₁ = u₂ + v₂) :
    u₁ - v₂ = u₂ - v₁ ∧
      ‖u₁ - v₂‖ ^ 2 + ‖u₂ - v₁‖ ^ 2 =
        ‖u₁ - v₁‖ ^ 2 + ‖u₂ - v₂‖ ^ 2 - 2 * ‖u₁ - u₂‖ ^ 2 := by
  have hcross : u₁ - v₂ = u₂ - v₁ := by
    have h1 : u₁ + v₁ - v₁ - v₂ = u₂ + v₂ - v₁ - v₂ := by rw [hmid]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  have hdv : v₁ - v₂ = -(u₁ - u₂) := by
    have h1 : u₁ + v₁ - u₁ - v₂ = u₂ + v₂ - u₁ - v₂ := by rw [hmid]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  have hpar := parallelogram_cross_pair u₁ v₁ u₂ v₂
  have hsum_eq : (u₁ - v₂) + (u₂ - v₁) = (2 : ℝ) • (u₁ - v₂) := by
    rw [← hcross, two_smul]
  have hdiff_eq : (u₁ - u₂) - (v₁ - v₂) = (2 : ℝ) • (u₁ - u₂) := by
    rw [hdv, sub_neg_eq_add, two_smul]
  rw [hsum_eq, hdiff_eq, norm_smul, norm_smul, Real.norm_ofNat] at hpar
  have hnorm_cross : ‖u₂ - v₁‖ = ‖u₁ - v₂‖ := by rw [hcross]
  refine ⟨hcross, ?_⟩
  rw [hnorm_cross]
  nlinarith

/-- **AMS13 Batch Cross-Pair Membership.**
If `(u₁, v₁)` and `(u₂, v₂)` share the same midpoint sum `u₁ + v₁ = u₂ + v₂` and both lie
in the close-pair set `S = {(u, v) | ‖u - v‖² ≤ R}`, then both cross-pairs `(u₁, v₂)` and
`(u₂, v₁)` are forced into `S`. -/
theorem ams13_batch_cross_pair_membership (u₁ v₁ u₂ v₂ : E) (R : ℝ)
    (hmid : u₁ + v₁ = u₂ + v₂)
    (h1 : ‖u₁ - v₁‖ ^ 2 ≤ R) (h2 : ‖u₂ - v₂‖ ^ 2 ≤ R) :
    ‖u₁ - v₂‖ ^ 2 ≤ R ∧ ‖u₂ - v₁‖ ^ 2 ≤ R := by
  have ⟨hcross, hid⟩ := ams13_midpoint_cross_pair_identity u₁ v₁ u₂ v₂ hmid
  have hnorm_cross : ‖u₂ - v₁‖ = ‖u₁ - v₂‖ := by rw [hcross]
  have hsq : 0 ≤ ‖u₁ - u₂‖ ^ 2 := sq_nonneg _
  rw [hnorm_cross] at hid ⊢
  constructor <;> linarith

end Parallelogram

end CliqueCountingUnconditional

end
