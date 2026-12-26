module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

/-!
# Core Formalized Lemmas for `ACC⁰` and Depth-`d` Threshold / Symmetric Circuits (`PEER27`)

This file formalizes the core algebraic, probabilistic, and combinatorial lemmas
underlying our paper on `ACC⁰` and depth-`d` threshold/symmetric circuits:

1. **1-Line `SYM → AC⁰₂(O(M)) ∘ THR` Reduction** (`sym_eq_disj_interval_thr`).
2. **Unate Indicator Bound & Sharp Margulis–Russo Geometric-Mean Bounds (`#7556`)**
   (`unate_indicator_bound`, `unate_indicator_bound_01`, `margulis_russo_geomean`,
    `margulis_russo_psi_geomean`, `mgf_size_tail`).
3. **1D Quantile DP Additive-Error Telescoping** (`quantile_dp_error_bound`).
4. **Disjoint-Interval Symmetry Bound** (`symmetric_disjoint_interval_le_half`).
5. **Khintchine + Paley–Zygmund `13/16` Anti-Concentration**
   (`paley_zygmund_tail_ge_3_16`, `paley_zygmund_13_16`).
6. **Upgraded Block-LO Depth Recurrence `α(2) = 1/2`, `α(d) = 1 / (7 · 3^(d-3) - 1)` (`d ≥ 3`) (`#7558`)**
   (`alpha_closed_form`, `alpha_pos`, `alpha_lt_half`, `alpha_values`,
    `alpha_induction_step_3`, `alpha_induction_step`).
7. **CAPP Telescoping Error Budget** (`capp_telescoping_error`).
8. **Zero-Bit-Overhead Shift-Walk Gap Amplification**
   (`shift_walk_amplification`, `shift_walk_amplification_lt_half`).
9. **Fan-In Split Wire Reduction** (`fanin_split_budget`).
-/

namespace Acc0DepthDThreshold

open Finset BigOperators

/-! ## Section 1: 1-Line `SYM → AC⁰₂(O(M)) ∘ THR` Reduction -/

section SymReduction

/-- Any symmetric Boolean function `f : ℕ → Bool` on inputs of sum `N ≤ M` equals the
disjunction over all accepting values `v ∈ {0, ..., M}` of the exact-interval threshold
predicate `N ≥ v ∧ N ≤ v`. -/
theorem sym_eq_disj_interval_thr (f : ℕ → Bool) (M N : ℕ) (hN : N ≤ M) :
    f N = true ↔ ∃ v ∈ Finset.range (M + 1), f v = true ∧ (v ≤ N ∧ N ≤ v) := by
  constructor
  · intro hf
    exact ⟨N, Finset.mem_range.mpr (Nat.lt_succ_of_le hN), hf, le_rfl, le_rfl⟩
  · rintro ⟨v, _, hv, h1, h2⟩
    have hEq : v = N := le_antisymm h1 h2
    rwa [← hEq]

end SymReduction

/-! ## Section 2: Unate Indicator & Sharp Margulis–Russo Geometric-Mean Bound -/

section MargulisRusso

/-- Pointwise unate indicator inequality on `[0, 1]`: for all real `a, d ∈ [0, 1]`,
`a * (1 - d) ≥ a - d`. -/
theorem unate_indicator_bound {a d : ℝ} (ha1 : a ≤ 1) (hd0 : 0 ≤ d) :
    a - d ≤ a * (1 - d) := by
  nlinarith

/-- Pointwise unate indicator inequality specialized to `{0, 1}`-valued indicators. -/
theorem unate_indicator_bound_01 {a d : ℝ} (ha : a = 0 ∨ a = 1) (hd : d = 0 ∨ d = 1) :
    a - d ≤ a * (1 - d) := by
  rcases ha with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- Sharp Margulis–Russo geometric-mean bound: for all `p ≥ 0` and `k ≥ 0`,
`min ((2 / √3) * p * √k, (5 / (2 √3)) * p² * k^(3/2)) ≤ √(5/3) * p^(3/2) * k`. -/
theorem margulis_russo_geomean {p k : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) :
    min ((2 / Real.sqrt 3) * p * Real.sqrt k)
        ((5 / (2 * Real.sqrt 3)) * p ^ 2 * k ^ (3 / 2 : ℝ))
      ≤ Real.sqrt (5 / 3) * p ^ (3 / 2 : ℝ) * k := by
  set A : ℝ := (2 / Real.sqrt 3) * p * Real.sqrt k
  set B : ℝ := (5 / (2 * Real.sqrt 3)) * p ^ 2 * k ^ (3 / 2 : ℝ)
  set C : ℝ := Real.sqrt (5 / 3) * p ^ (3 / 2 : ℝ) * k
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hmin0 : 0 ≤ min A B := le_min hA0 hB0
  have hsq : (min A B) ^ 2 ≤ C ^ 2 := by
    have hmin_le : (min A B) ^ 2 ≤ A * B := by
      rw [sq]
      exact mul_le_mul (min_le_left A B) (min_le_right A B) hmin0 hA0
    have hAB_eq : A * B = C ^ 2 := by
      have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
      have hk_rpow : Real.sqrt k * k ^ (3 / 2 : ℝ) = k ^ 2 := by
        rw [Real.sqrt_eq_rpow]
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
          rw [← Real.rpow_add hkpos]
          norm_num
      have hp_rpow : (p ^ (3 / 2 : ℝ)) ^ 2 = p * p ^ 2 := by
        rw [← Real.rpow_natCast (p ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hp]
        norm_num
        ring
      have hsqrt53 : (Real.sqrt (5 / 3)) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
      calc
        A * B
            = ((2 / Real.sqrt 3) * (5 / (2 * Real.sqrt 3))) * (p * p ^ 2) *
                (Real.sqrt k * k ^ (3 / 2 : ℝ)) := by ring
        _ = (5 / (Real.sqrt 3 * Real.sqrt 3)) * (p * p ^ 2) * k ^ 2 := by
            rw [hk_rpow]
            field_simp [hsqrt3_ne]
        _ = (5 / 3) * (p * p ^ 2) * k ^ 2 := by rw [hsqrt3]
        _ = (Real.sqrt (5 / 3)) ^ 2 * (p ^ (3 / 2 : ℝ)) ^ 2 * k ^ 2 := by
            rw [hsqrt53, hp_rpow]
        _ = C ^ 2 := by ring
    linarith
  nlinarith

/-- Sharp Margulis–Russo `ψ`-functional geometric-mean bound (`#7556`): for all `p ≥ 0` and
`k ≥ 0`, `min ((2 / √3) * p * √k, (2 / √3) * p² * k^(3/2)) ≤ (2 / √3) * p^(3/2) * k`. -/
theorem margulis_russo_psi_geomean {p k : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) :
    min ((2 / Real.sqrt 3) * p * Real.sqrt k)
        ((2 / Real.sqrt 3) * p ^ 2 * k ^ (3 / 2 : ℝ))
      ≤ (2 / Real.sqrt 3) * p ^ (3 / 2 : ℝ) * k := by
  set A : ℝ := (2 / Real.sqrt 3) * p * Real.sqrt k
  set B : ℝ := (2 / Real.sqrt 3) * p ^ 2 * k ^ (3 / 2 : ℝ)
  set C : ℝ := (2 / Real.sqrt 3) * p ^ (3 / 2 : ℝ) * k
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hmin0 : 0 ≤ min A B := le_min hA0 hB0
  have hsq : (min A B) ^ 2 ≤ C ^ 2 := by
    have hmin_le : (min A B) ^ 2 ≤ A * B := by
      rw [sq]
      exact mul_le_mul (min_le_left A B) (min_le_right A B) hmin0 hA0
    have hAB_eq : A * B = C ^ 2 := by
      have hk_rpow : Real.sqrt k * k ^ (3 / 2 : ℝ) = k ^ 2 := by
        rw [Real.sqrt_eq_rpow]
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
          rw [← Real.rpow_add hkpos]
          norm_num
      have hp_rpow : (p ^ (3 / 2 : ℝ)) ^ 2 = p * p ^ 2 := by
        rw [← Real.rpow_natCast (p ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hp]
        norm_num
        ring
      calc
        A * B
            = (2 / Real.sqrt 3) ^ 2 * (p * p ^ 2) * (Real.sqrt k * k ^ (3 / 2 : ℝ)) := by ring
        _ = (2 / Real.sqrt 3) ^ 2 * (p ^ (3 / 2 : ℝ)) ^ 2 * k ^ 2 := by
            rw [hk_rpow, hp_rpow]
        _ = C ^ 2 := by ring
    linarith
  nlinarith

/-- MGF size-tail exponential decay identity (`#7556`): for any `m ≥ 0` (e.g., `m = p n / 2`),
`2^m * exp(-m) = exp(-(1 - ln 2) * m)`, which is strictly less than `1` whenever `m > 0`. -/
theorem mgf_size_tail {m : ℝ} :
    (2 : ℝ) ^ m * Real.exp (-m) = Real.exp (-(1 - Real.log 2) * m) ∧
    (0 < m → Real.exp (-(1 - Real.log 2) * m) < 1) := by
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1
    ring
  · intro hm
    rw [Real.exp_lt_one_iff]
    nlinarith

end MargulisRusso

/-! ## Section 3: 1D Quantile DP Additive-Error Telescoping -/

section QuantileDP

/-- Additive-error telescoping for 1D quantile dynamic programming: if `F` satisfies the
exact convolution recurrence `F (r + 1) t = (1 - q r) * F r t + q r * F r (t - w r)` with
`q r ∈ [0, 1]`, and each DP step `Ftilde (r + 1)` incurs additive re-quantization error
at most `δ` relative to the convex combination of `Ftilde r`, then
`|Ftilde k t - F k t| ≤ k * δ` for all `k` and `t`. -/
theorem quantile_dp_error_bound
    (F Ftilde : ℕ → ℝ → ℝ) (q w : ℕ → ℝ) (δ : ℝ)
    (h0 : ∀ t, Ftilde 0 t = F 0 t)
    (hq : ∀ r, 0 ≤ q r ∧ q r ≤ 1)
    (hF : ∀ r t, F (r + 1) t = (1 - q r) * F r t + q r * F r (t - w r))
    (hstep : ∀ r t, |Ftilde (r + 1) t - ((1 - q r) * Ftilde r t + q r * Ftilde r (t - w r))| ≤ δ) :
    ∀ k t, |Ftilde k t - F k t| ≤ (k : ℝ) * δ := by
  intro k
  induction k with
  | zero =>
    intro t
    simp [h0 t]
  | succ r ih =>
    intro t
    set M := (1 - q r) * Ftilde r t + q r * Ftilde r (t - w r)
    have htri : |Ftilde (r + 1) t - F (r + 1) t| ≤
        |Ftilde (r + 1) t - M| + |M - F (r + 1) t| := by
      simpa [sub_add_sub_cancel] using abs_add_le (Ftilde (r + 1) t - M) (M - F (r + 1) t)
    have hq0 : 0 ≤ q r := (hq r).1
    have hq1 : 0 ≤ 1 - q r := by linarith [(hq r).2]
    have hdiff : M - F (r + 1) t =
        (1 - q r) * (Ftilde r t - F r t) + q r * (Ftilde r (t - w r) - F r (t - w r)) := by
      rw [hF r t]
      dsimp only [M]
      ring
    have hconv : |M - F (r + 1) t| ≤ (r : ℝ) * δ := by
      rw [hdiff]
      calc
        |(1 - q r) * (Ftilde r t - F r t) + q r * (Ftilde r (t - w r) - F r (t - w r))|
            ≤ |(1 - q r) * (Ftilde r t - F r t)| + |q r * (Ftilde r (t - w r) - F r (t - w r))| :=
          abs_add_le _ _
        _ = (1 - q r) * |Ftilde r t - F r t| + q r * |Ftilde r (t - w r) - F r (t - w r)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq1, abs_of_nonneg hq0]
        _ ≤ (1 - q r) * ((r : ℝ) * δ) + q r * ((r : ℝ) * δ) := by
          gcongr
          · exact ih t
          · exact ih (t - w r)
        _ = (r : ℝ) * δ := by ring
    have hstep_r := hstep r t
    push_cast
    linarith

end QuantileDP

/-! ## Section 4: Disjoint-Interval Symmetry Bound -/

section SymmetryDisjoint

/-- For any symmetric finite random variable `Z` (with probability weights `p` on `s`)
and any center `c` with `|c| > σ / 4` (`σ > 0`), the intervals `[c - σ/4, c + σ/4]` and
`[-c - σ/4, -c + σ/4]` are disjoint, hence `Pr[Z ∈ [c - σ/4, c + σ/4]] ≤ 1 / 2`. -/
theorem symmetric_disjoint_interval_le_half
    {Ω : Type*} [DecidableEq Ω] (s : Finset Ω) (p Z : Ω → ℝ) (c σ : ℝ)
    (hp_nonneg : ∀ ω ∈ s, 0 ≤ p ω)
    (hp_sum : ∑ ω ∈ s, p ω = 1)
    (hsym : ∀ a b : ℝ,
      ∑ ω ∈ s.filter (fun ω => a ≤ Z ω ∧ Z ω ≤ b), p ω =
      ∑ ω ∈ s.filter (fun ω => a ≤ -Z ω ∧ -Z ω ≤ b), p ω)
    (_hσ : 0 < σ) (hc : σ / 4 < |c|) :
    ∑ ω ∈ s.filter (fun ω => c - σ / 4 ≤ Z ω ∧ Z ω ≤ c + σ / 4), p ω ≤ 1 / 2 := by
  set A := s.filter (fun ω => c - σ / 4 ≤ Z ω ∧ Z ω ≤ c + σ / 4)
  set B := s.filter (fun ω => -c - σ / 4 ≤ Z ω ∧ Z ω ≤ -c + σ / 4)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ω hωA hωB
    simp only [A, B, Finset.mem_filter] at hωA hωB
    rcases le_or_gt 0 c with hc0 | hc0
    · rw [abs_of_nonneg hc0] at hc
      linarith [hωA.2.1, hωB.2.2]
    · rw [abs_of_neg hc0] at hc
      linarith [hωA.2.2, hωB.2.1]
  have hB_eq : B = s.filter (fun ω => c - σ / 4 ≤ -Z ω ∧ -Z ω ≤ c + σ / 4) := by
    ext ω
    simp only [B, Finset.mem_filter]
    constructor <;> rintro ⟨hω, h1, h2⟩ <;> exact ⟨hω, by linarith, by linarith⟩
  have hsym_AB : ∑ ω ∈ A, p ω = ∑ ω ∈ B, p ω := by
    rw [hB_eq]
    exact hsym (c - σ / 4) (c + σ / 4)
  have hsum_union : ∑ ω ∈ A, p ω + ∑ ω ∈ B, p ω = ∑ ω ∈ A ∪ B, p ω :=
    (Finset.sum_union hdisj).symm
  have hsub : A ∪ B ⊆ s := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle1 : ∑ ω ∈ A ∪ B, p ω ≤ 1 := by
    rw [← hp_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω hω _ => hp_nonneg ω hω)
  linarith

end SymmetryDisjoint

/-! ## Section 5: Khintchine + Paley–Zygmund `13/16` Anti-Concentration -/

section PaleyZygmund

/-- Paley–Zygmund tail bound with Khintchine fourth-moment constant `3`:
if `E[Z²] = σ² > 0` and `E[Z⁴] ≤ 3 σ⁴`, then `Pr[Z² > σ² / 4] ≥ 3 / 16`. -/
theorem paley_zygmund_tail_ge_3_16
    {Ω : Type*} [DecidableEq Ω] (s : Finset Ω) (p Z : Ω → ℝ) (σ : ℝ)
    (hp_nonneg : ∀ ω ∈ s, 0 ≤ p ω)
    (hp_sum : ∑ ω ∈ s, p ω = 1)
    (hσ : 0 < σ)
    (h2 : ∑ ω ∈ s, p ω * (Z ω) ^ 2 = σ ^ 2)
    (h4 : ∑ ω ∈ s, p ω * (Z ω) ^ 4 ≤ 3 * σ ^ 4) :
    (3 : ℝ) / 16 ≤ ∑ ω ∈ s.filter (fun ω => σ ^ 2 / 4 < (Z ω) ^ 2), p ω := by
  set A := s.filter (fun ω => σ ^ 2 / 4 < (Z ω) ^ 2)
  set B := s.filter (fun ω => ¬(σ ^ 2 / 4 < (Z ω) ^ 2))
  have hsplit : ∑ ω ∈ A, p ω * (Z ω) ^ 2 + ∑ ω ∈ B, p ω * (Z ω) ^ 2 = σ ^ 2 := by
    rw [← h2]
    exact Finset.sum_filter_add_sum_filter_not s (fun ω => σ ^ 2 / 4 < (Z ω) ^ 2)
      (fun ω => p ω * (Z ω) ^ 2)
  have hB_bound : ∑ ω ∈ B, p ω * (Z ω) ^ 2 ≤ σ ^ 2 / 4 := by
    calc
      ∑ ω ∈ B, p ω * (Z ω) ^ 2
          ≤ ∑ ω ∈ B, p ω * (σ ^ 2 / 4) := by
            apply Finset.sum_le_sum
            intro ω hω
            simp only [B, Finset.mem_filter, not_lt] at hω
            exact mul_le_mul_of_nonneg_left hω.2 (hp_nonneg ω hω.1)
      _ = (∑ ω ∈ B, p ω) * (σ ^ 2 / 4) := by rw [Finset.sum_mul]
      _ ≤ 1 * (σ ^ 2 / 4) := by
            have hB_le : ∑ ω ∈ B, p ω ≤ 1 := by
              rw [← hp_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun ω hω _ => hp_nonneg ω hω)
            have hσ2 : 0 ≤ σ ^ 2 / 4 := by positivity
            exact mul_le_mul_of_nonneg_right hB_le hσ2
      _ = σ ^ 2 / 4 := one_mul _
  have hA_lower : (3 / 4 : ℝ) * σ ^ 2 ≤ ∑ ω ∈ A, p ω * (Z ω) ^ 2 := by linarith
  have hcs :
      (∑ ω ∈ A, p ω * (Z ω) ^ 2) ^ 2 ≤
      (∑ ω ∈ A, p ω) * (∑ ω ∈ A, p ω * (Z ω) ^ 4) := by
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun ω => Real.sqrt (p ω))
      (fun ω => Real.sqrt (p ω) * (Z ω) ^ 2)
    have hL : ∑ ω ∈ A, Real.sqrt (p ω) * (Real.sqrt (p ω) * (Z ω) ^ 2) =
        ∑ ω ∈ A, p ω * (Z ω) ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hp0 : 0 ≤ p ω := hp_nonneg ω (Finset.mem_filter.mp hω).1
      rw [← mul_assoc, Real.mul_self_sqrt hp0]
    have hR1 : ∑ ω ∈ A, (Real.sqrt (p ω)) ^ 2 = ∑ ω ∈ A, p ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      exact Real.sq_sqrt (hp_nonneg ω (Finset.mem_filter.mp hω).1)
    have hR2 : ∑ ω ∈ A, (Real.sqrt (p ω) * (Z ω) ^ 2) ^ 2 = ∑ ω ∈ A, p ω * (Z ω) ^ 4 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hp0 : 0 ≤ p ω := hp_nonneg ω (Finset.mem_filter.mp hω).1
      rw [mul_pow, Real.sq_sqrt hp0]
      ring
    rwa [hL, hR1, hR2] at hcs_raw
  have hA4_le : ∑ ω ∈ A, p ω * (Z ω) ^ 4 ≤ 3 * σ ^ 4 := by
    calc
      ∑ ω ∈ A, p ω * (Z ω) ^ 4
          ≤ ∑ ω ∈ s, p ω * (Z ω) ^ 4 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro ω hω _
            exact mul_nonneg (hp_nonneg ω hω) (by positivity)
      _ ≤ 3 * σ ^ 4 := h4
  have hA_nonneg : 0 ≤ ∑ ω ∈ A, p ω :=
    Finset.sum_nonneg (fun ω hω => hp_nonneg ω (Finset.mem_filter.mp hω).1)
  have hsq_lower : ((3 / 4 : ℝ) * σ ^ 2) ^ 2 ≤ (∑ ω ∈ A, p ω * (Z ω) ^ 2) ^ 2 := by
    have h0 : 0 ≤ (3 / 4 : ℝ) * σ ^ 2 := by positivity
    nlinarith
  have hprod : ((3 / 4 : ℝ) * σ ^ 2) ^ 2 ≤ (∑ ω ∈ A, p ω) * (3 * σ ^ 4) := by
    calc
      ((3 / 4 : ℝ) * σ ^ 2) ^ 2
          ≤ (∑ ω ∈ A, p ω * (Z ω) ^ 2) ^ 2 := hsq_lower
      _ ≤ (∑ ω ∈ A, p ω) * (∑ ω ∈ A, p ω * (Z ω) ^ 4) := hcs
      _ ≤ (∑ ω ∈ A, p ω) * (3 * σ ^ 4) := mul_le_mul_of_nonneg_left hA4_le hA_nonneg
  have hσ4 : 0 < σ ^ 4 := by positivity
  nlinarith

/-- Khintchine + Paley–Zygmund `13/16` anti-concentration:
under `E[Z²] = σ² > 0` and `E[Z⁴] ≤ 3 σ⁴`, `Pr[|Z| ≤ σ / 2] ≤ 13 / 16`. -/
theorem paley_zygmund_13_16
    {Ω : Type*} [DecidableEq Ω] (s : Finset Ω) (p Z : Ω → ℝ) (σ : ℝ)
    (hp_nonneg : ∀ ω ∈ s, 0 ≤ p ω)
    (hp_sum : ∑ ω ∈ s, p ω = 1)
    (hσ : 0 < σ)
    (h2 : ∑ ω ∈ s, p ω * (Z ω) ^ 2 = σ ^ 2)
    (h4 : ∑ ω ∈ s, p ω * (Z ω) ^ 4 ≤ 3 * σ ^ 4) :
    ∑ ω ∈ s.filter (fun ω => |Z ω| ≤ σ / 2), p ω ≤ 13 / 16 := by
  have htail := paley_zygmund_tail_ge_3_16 s p Z σ hp_nonneg hp_sum hσ h2 h4
  have hcompl_eq :
      s.filter (fun ω => |Z ω| ≤ σ / 2) =
      s.filter (fun ω => ¬(σ ^ 2 / 4 < (Z ω) ^ 2)) := by
    ext ω
    simp only [Finset.mem_filter, not_lt]
    constructor <;> rintro ⟨hω, h⟩ <;> refine ⟨hω, ?_⟩
    · have h1 : |Z ω| ^ 2 ≤ (σ / 2) ^ 2 := by nlinarith [abs_nonneg (Z ω)]
      rw [sq_abs] at h1
      linarith
    · have h1 : |Z ω| ^ 2 ≤ (σ / 2) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Z ω)]
  have hpart :
      ∑ ω ∈ s.filter (fun ω => σ ^ 2 / 4 < (Z ω) ^ 2), p ω +
      ∑ ω ∈ s.filter (fun ω => ¬(σ ^ 2 / 4 < (Z ω) ^ 2)), p ω = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hp_sum]
  rw [hcompl_eq]
  linarith

end PaleyZygmund

/-! ## Section 6: Closed-Form Depth Recurrence `α(d)` -/

section DepthRecurrence

/-- The upgraded Block-LO depth-`d` wire-exponent sequence `α(d)` (`#7558`), defined
recursively by `α(2) = 1/2`, `α(3) = 1/6`, and `α(d + 1) = α(d) / (3 + 2 α(d))` for `d ≥ 3`. -/
def alpha : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 1 / 6
  | d + 4 => alpha (d + 3) / (3 + 2 * alpha (d + 3))

/-- Exact closed form for all `d ≥ 3`: `α(d) = 1 / (7 · 3^(d - 3) - 1)`. -/
theorem alpha_closed_form (d : ℕ) (hd : 3 ≤ d) :
    alpha d = (1 : ℚ) / (7 * (3 : ℚ) ^ (d - 3) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero =>
    norm_num [alpha]
  | succ k ih =>
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have hden1 : (7 : ℚ) * (3 : ℚ) ^ k - 1 ≠ 0 := by linarith
    have hden2 : (7 : ℚ) * (3 : ℚ) ^ (k + 1) - 1 ≠ 0 := by
      have h2 : (1 : ℚ) ≤ (3 : ℚ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      linarith
    have hstep : alpha (k + 1 + 3) = alpha (k + 3) / (3 + 2 * alpha (k + 3)) := rfl
    rw [hstep, ih]
    simp only [Nat.add_sub_cancel]
    have hden4 : (3 : ℚ) + 2 * (1 / (7 * (3 : ℚ) ^ k - 1)) ≠ 0 := by
      have hpos : (0 : ℚ) < 7 * (3 : ℚ) ^ k - 1 := by linarith
      positivity
    rw [div_eq_div_iff hden4 hden2, pow_succ]
    field_simp [hden1]
    ring

/-- Strict positivity: `α(d) > 0` for all `d ≥ 2`. -/
theorem alpha_pos (d : ℕ) (hd : 2 ≤ d) : 0 < alpha d := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · norm_num [alpha]
  · rw [alpha_closed_form d hd3]
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ (d - 3) := one_le_pow₀ (by norm_num)
    have hden : (0 : ℚ) < 7 * (3 : ℚ) ^ (d - 3) - 1 := by linarith
    positivity

/-- Upper bound `α(d) < 1 / 2` for all `d ≥ 3`. -/
theorem alpha_lt_half (d : ℕ) (hd : 3 ≤ d) : alpha d < 1 / 2 := by
  rw [alpha_closed_form d hd]
  have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ (d - 3) := one_le_pow₀ (by norm_num)
  have hden : (0 : ℚ) < 7 * (3 : ℚ) ^ (d - 3) - 1 := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

/-- Concrete exact values of `α(d)` at `d = 2, 3, 4, 5`. -/
theorem alpha_values :
    alpha 2 = 1 / 2 ∧ alpha 3 = 1 / 6 ∧ alpha 4 = 1 / 20 ∧ alpha 5 = 1 / 62 := by
  norm_num [alpha]

/-- Depth-3 induction-step identity: `(1 - 2 α(3)) (1 + α(2)) = 1`. -/
theorem alpha_induction_step_3 :
    (1 - 2 * alpha 3) * (1 + alpha 2) = 1 := by
  norm_num [alpha]

/-- Exact induction-step identity for `d ≥ 4`:
`(1 - 2 α(d)) (1 + α(d - 1)) = 1 + α(d)`. -/
theorem alpha_induction_step (d : ℕ) (hd : 4 ≤ d) :
    (1 - 2 * alpha d) * (1 + alpha (d - 1)) = 1 + alpha d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hrec : alpha (k + 4) = alpha (k + 3) / (3 + 2 * alpha (k + 3)) := rfl
  have hsub : k + 4 - 1 = k + 3 := by omega
  rw [hsub, hrec]
  have hpos : 0 < alpha (k + 3) := alpha_pos (k + 3) (by omega)
  have hne : (3 : ℚ) + 2 * alpha (k + 3) ≠ 0 := by linarith
  field_simp [hne]
  ring

end DepthRecurrence

/-! ## Section 7: CAPP Telescoping Error Budget -/

section CAPPBudget

/-- CAPP telescoping error budget: if `W ≥ 1`, per-wire error `δ₀ ≤ 1 / (100 W)`,
and Markov failure probability `p_fail ≤ 1 / 100`, then total error is at most `3 / 100 < 1 / 10`. -/
theorem capp_telescoping_error {W δ₀ p_fail : ℝ}
    (hW : 1 ≤ W) (hδ : δ₀ ≤ 1 / (100 * W)) (hp : p_fail ≤ 1 / 100) :
    2 * W * δ₀ + p_fail ≤ 3 / 100 ∧ 2 * W * δ₀ + p_fail < 1 / 10 := by
  have hWpos : 0 < W := by linarith
  have hterm : 2 * W * δ₀ ≤ 2 / 100 := by
    calc
      2 * W * δ₀ ≤ 2 * W * (1 / (100 * W)) := by
        exact mul_le_mul_of_nonneg_left hδ (by linarith)
      _ = 2 / 100 := by field_simp [ne_of_gt hWpos]
  constructor <;> linarith

end CAPPBudget

/-! ## Section 8: Zero-Bit-Overhead Shift-Walk Gap Amplification -/

section ShiftWalk

/-- Exponential decay bound for the zero-bit-overhead shift walk:
for `g ∈ (0, 1)` and `t ≥ 1`, `(1 - g) (1 - g / 2)^(t - 1) ≤ exp(-g (t + 1) / 2)`. -/
theorem shift_walk_amplification {g : ℝ} {t : ℕ}
    (hg0 : 0 < g) (hg1 : g < 1) (ht : 1 ≤ t) :
    (1 - g) * (1 - g / 2) ^ (t - 1) ≤ Real.exp (-g * ((t : ℝ) + 1) / 2) := by
  have h1 : 1 - g ≤ Real.exp (-g) := by
    linarith [Real.add_one_le_exp (-g)]
  have h2 : 1 - g / 2 ≤ Real.exp (-g / 2) := by
    linarith [Real.add_one_le_exp (-g / 2)]
  have h1_nonneg : 0 ≤ 1 - g := by linarith
  have h2_nonneg : 0 ≤ 1 - g / 2 := by linarith
  have hpow : (1 - g / 2) ^ (t - 1) ≤ (Real.exp (-g / 2)) ^ (t - 1) :=
    pow_le_pow_left₀ h2_nonneg h2 (t - 1)
  have hmul :
      (1 - g) * (1 - g / 2) ^ (t - 1) ≤ Real.exp (-g) * (Real.exp (-g / 2)) ^ (t - 1) :=
    mul_le_mul h1 hpow (pow_nonneg h2_nonneg _) (le_of_lt (Real.exp_pos _))
  have hexp_eq :
      Real.exp (-g) * (Real.exp (-g / 2)) ^ (t - 1) = Real.exp (-g * ((t : ℝ) + 1) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [Nat.cast_sub ht, Nat.cast_one]
    ring
  linarith

/-- Gap amplification below `1 / 2`: for `g ∈ (0, 1)` and `t ≥ 1` with `t ≥ 2 ln(2) / g`,
`(1 - g) (1 - g / 2)^(t - 1) < 1 / 2`. -/
theorem shift_walk_amplification_lt_half {g : ℝ} {t : ℕ}
    (hg0 : 0 < g) (hg1 : g < 1) (ht : 1 ≤ t) (ht_log : 2 * Real.log 2 / g ≤ (t : ℝ)) :
    (1 - g) * (1 - g / 2) ^ (t - 1) < 1 / 2 := by
  have hle := shift_walk_amplification hg0 hg1 ht
  have hgt : 2 * Real.log 2 ≤ g * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_log (le_of_lt hg0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hg0)] at this
  have hexp_lt : Real.exp (-g * ((t : ℝ) + 1) / 2) < Real.exp (-Real.log 2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  linarith

end ShiftWalk

/-! ## Section 9: Fan-In Split Wire Reduction -/

section FanInSplit

/-- Fan-in split wire reduction: partitioning layer-1 gates `G` with fan-ins `k : ι → ℝ`
into small fan-in (`k i ≤ K`) and large fan-in (`K < k i`), under total wire budget
`∑ i ∈ G, k i ≤ n ^ (1 + α - ε)` with restriction probability `p = n ^ (-β)` and threshold
`K = n ^ γ` (`n ≥ 1`), the combined small-gate Margulis–Russo budget and large-gate count
satisfies
`(∑_{k_i ≤ K} c p^(3/2) k_i) + |{i ∈ G : k_i > K}| ≤ c n^(1 + α - ε - 3/2 β) + n^(1 + α - ε - γ)`. -/
theorem fanin_split_budget
    {ι : Type*} [DecidableEq ι] (G : Finset ι) (k : ι → ℝ)
    (n α ε β γ c : ℝ)
    (hn : 1 ≤ n) (hc : 0 ≤ c)
    (hk_nonneg : ∀ i ∈ G, 0 ≤ k i)
    (hW : ∑ i ∈ G, k i ≤ n ^ (1 + α - ε)) :
    (∑ i ∈ G.filter (fun i => k i ≤ n ^ γ), c * (n ^ (-β)) ^ (3 / 2 : ℝ) * k i) +
      ((G.filter (fun i => n ^ γ < k i)).card : ℝ)
      ≤ c * n ^ (1 + α - ε - (3 / 2 : ℝ) * β) + n ^ (1 + α - ε - γ) := by
  have hn_pos : 0 < n := by linarith
  have hK_pos : 0 < n ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have hsmall_sum : ∑ i ∈ G.filter (fun i => k i ≤ n ^ γ), k i ≤ ∑ i ∈ G, k i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => hk_nonneg i hi)
  have hsmall :
      ∑ i ∈ G.filter (fun i => k i ≤ n ^ γ), c * (n ^ (-β)) ^ (3 / 2 : ℝ) * k i
        ≤ c * n ^ (1 + α - ε - (3 / 2 : ℝ) * β) := by
    rw [← Finset.mul_sum]
    have hcoeff_nonneg : 0 ≤ c * (n ^ (-β)) ^ (3 / 2 : ℝ) := by positivity
    have h1 : c * (n ^ (-β)) ^ (3 / 2 : ℝ) * (∑ i ∈ G.filter (fun i => k i ≤ n ^ γ), k i)
        ≤ c * (n ^ (-β)) ^ (3 / 2 : ℝ) * n ^ (1 + α - ε) :=
      mul_le_mul_of_nonneg_left (le_trans hsmall_sum hW) hcoeff_nonneg
    have h2 : c * (n ^ (-β)) ^ (3 / 2 : ℝ) * n ^ (1 + α - ε) =
        c * n ^ (1 + α - ε - (3 / 2 : ℝ) * β) := by
      rw [← Real.rpow_mul (le_of_lt hn_pos), mul_assoc, ← Real.rpow_add hn_pos]
      congr 2
      ring
    linarith
  have hlarge :
      ((G.filter (fun i => n ^ γ < k i)).card : ℝ) ≤ n ^ (1 + α - ε - γ) := by
    have hcard_mul :
        ((G.filter (fun i => n ^ γ < k i)).card : ℝ) * n ^ γ ≤ ∑ i ∈ G, k i := by
      calc
        ((G.filter (fun i => n ^ γ < k i)).card : ℝ) * n ^ γ
            = ∑ _i ∈ G.filter (fun i => n ^ γ < k i), n ^ γ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ G.filter (fun i => n ^ γ < k i), k i := by
              apply Finset.sum_le_sum
              intro i hi
              exact le_of_lt (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i ∈ G, k i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun i hi _ => hk_nonneg i hi)
    have hdiv : ((G.filter (fun i => n ^ γ < k i)).card : ℝ) ≤ n ^ (1 + α - ε) / n ^ γ := by
      rw [le_div_iff₀ hK_pos]
      exact le_trans hcard_mul hW
    rwa [← Real.rpow_sub hn_pos] at hdiv
  linarith

end FanInSplit

end Acc0DepthDThreshold
