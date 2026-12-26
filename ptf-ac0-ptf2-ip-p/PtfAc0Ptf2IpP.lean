module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Selected Scalar and Finite-Set Lemmas for `PTF_d ∘ AC⁰_h ∘ PTF₂` and `AC⁰_h[p] ∘ PTF₂` vs `IP_n`

This file formalizes selected scalar, arithmetic, and finite-set lemmas supporting the paper's
average-case lower bounds for `PTF_d ∘ AC⁰_h ∘ PTF₂^(cross-rank)` (Theorem 1) and
`AC⁰_h[p] ∘ PTF₂^(cross-rank)` (Theorem 2, odd prime `p`, with no top `PTF` gate) against
binary Inner Product `IP_n(x, y) = ⟨x, y⟩ mod 2`:
1. Odd-integer margin inequalities and finite-domain threshold tie elimination.
2. Tarui (1993) zero/isolated OR evaluations, single-factor/single-layer magnitude bounds,
   and an exact power formula for a recursively defined magnitude sequence.
3. Two-set cardinality subtraction, real-arithmetic error budgets (quarters and thirds),
   and the odd-prime `{0, 1} → {+1, -1}` affine check over `ZMod p`.
4. Unweighted binomial sum bound and `logb` power/monotonicity inequalities.
5. Exponent positivity checks, a depth-sum identity, and an algebraic rearrangement for
   the discriminator-style `M²` majority fan-in bound.

No circuit model, LP integerization, Sauer–Shelah sampling, isolation probability, DAG
induction, sign-rank, finite-field rigidity, or end-to-end lower bound is formalized here.
-/

namespace PtfAc0Ptf2IpP

/-! ## 1. Tie-Free Odd-Integer Margin and Threshold Tie Elimination -/

/-- For any integer `V`, the odd-integer shifted form `-(2 * V + 1)` has magnitude at least `1`
and is nonzero (eliminating ties at `0`). -/
theorem odd_int_abs_ge_one (V : ℤ) : 1 ≤ |-(2 * V + 1)| ∧ -(2 * V + 1) ≠ 0 := by
  constructor
  · rcases le_or_gt 0 V with hV | hV
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      omega
  · omega

/-- If `V ≥ 0`, then `-(2 * V + 1) < 0`. -/
theorem odd_int_sign_neg_of_pos (V : ℤ) (hV : 0 ≤ V) : -(2 * V + 1) < 0 := by
  omega

/-- If `V ≤ -1`, then `-(2 * V + 1) > 0`. -/
theorem odd_int_sign_pos_of_neg (V : ℤ) (hV : V ≤ -1) : -(2 * V + 1) > 0 := by
  omega

/-- On any finite domain `S`, if at least one input satisfies `f x < θ`, then there exists a
strictly smaller threshold `θ' < θ` that preserves the threshold predicate `f x ≥ θ` on `S`
while having zero ties (`f x ≠ θ'`) on `S`. -/
theorem tie_elimination_strict_gap {α : Type*} (S : Finset α) (f : α → ℝ) (θ : ℝ)
    (h : ∃ x ∈ S, f x < θ) :
    ∃ θ' < θ, ∀ x ∈ S, (f x ≥ θ ↔ f x > θ') ∧ f x ≠ θ' := by
  classical
  let B := S.filter (fun x => f x < θ)
  have hB : B.Nonempty := by
    rcases h with ⟨x, hxS, hfx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hfx⟩⟩
  let m := (B.image f).max' (hB.image f)
  have hm_lt : m < θ := by
    have hm_mem : m ∈ B.image f := Finset.max'_mem (B.image f) (hB.image f)
    rcases Finset.mem_image.mp hm_mem with ⟨y, hyB, hfy⟩
    rw [← hfy]
    exact (Finset.mem_filter.mp hyB).2
  refine ⟨(m + θ) / 2, by linarith, ?_⟩
  intro x hxS
  by_cases hfx : f x < θ
  · have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxS, hfx⟩
    have hfx_le_m : f x ≤ m :=
      Finset.le_max' (B.image f) (f x) (Finset.mem_image_of_mem f hxB)
    constructor
    · constructor <;> intro h1 <;> linarith
    · linarith
  · have hfx' : θ ≤ f x := le_of_not_gt hfx
    constructor
    · constructor <;> intro h1 <;> linarith
    · linarith

/-! ## 2. Tarui (1993) Integer Polynomial Exactness and Magnitude Bounds -/

/-- At the all-zero input `z = 0`, Tarui's OR-approximating integer polynomial evaluates
exactly to `0`. -/
theorem tarui_or_zero_exact {k M : ℕ} (S : Fin k → Finset (Fin M)) :
    1 - ∏ j : Fin k, (1 - ∑ _i ∈ S j, (0 : ℤ)) = 0 := by
  simp

/-- If some sampled subset `S j₀` isolates a single `1` (i.e., `∑ i ∈ S j₀, z i = 1`), then
Tarui's OR-approximating integer polynomial evaluates exactly to `1`. -/
theorem tarui_or_isolated_exact {k M : ℕ} (S : Fin k → Finset (Fin M)) (z : Fin M → ℤ)
    (h : ∃ j₀ : Fin k, ∑ i ∈ S j₀, z i = 1) :
    1 - ∏ j : Fin k, (1 - ∑ i ∈ S j, z i) = 1 := by
  rcases h with ⟨j₀, hj₀⟩
  have hprod : ∏ j : Fin k, (1 - ∑ i ∈ S j, z i) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    omega
  omega

/-- Magnitude bound for a single factor `1 - ∑ i ∈ A, z i` of a Tarui OR-polynomial. -/
theorem tarui_factor_magnitude_bound {M : ℕ} (A : Finset (Fin M)) (z : Fin M → ℤ)
    (S M_prev : ℤ) (hz : ∀ i ∈ A, |z i| ≤ M_prev) (hM : 1 ≤ M_prev)
    (hcard : (A.card : ℤ) ≤ S) (hS : 1 ≤ S) :
    |1 - ∑ i ∈ A, z i| ≤ 2 * S * M_prev := by
  have hsum : |∑ i ∈ A, z i| ≤ S * M_prev := by
    calc
      |∑ i ∈ A, z i| ≤ ∑ i ∈ A, |z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, M_prev := Finset.sum_le_sum hz
      _ = (A.card : ℤ) * M_prev := by simp
      _ ≤ S * M_prev := mul_le_mul_of_nonneg_right hcard (by omega)
  have h1 : 1 ≤ S * M_prev := by nlinarith
  have htri : |1 - ∑ i ∈ A, z i| ≤ 1 + |∑ i ∈ A, z i| := by
    have := abs_sub (1 : ℤ) (∑ i ∈ A, z i)
    simpa using this
  linarith

/-- Magnitude bound for a degree-`d₁` Tarui OR-layer: if every input has magnitude `≤ M_prev`
and each sampled subset has size `≤ S` (`S ≥ 1, M_prev ≥ 1`), then the output magnitude is at
most `(4 * S * M_prev) ^ d₁`. -/
theorem tarui_layer_magnitude_bound {d₁ M : ℕ} (A : Fin d₁ → Finset (Fin M))
    (z : Fin M → ℤ) (S M_prev : ℤ)
    (hz : ∀ i, |z i| ≤ M_prev) (hM : 1 ≤ M_prev)
    (hcard : ∀ j, ((A j).card : ℤ) ≤ S) (hS : 1 ≤ S) :
    |1 - ∏ j : Fin d₁, (1 - ∑ i ∈ A j, z i)| ≤ (4 * S * M_prev) ^ d₁ := by
  cases d₁ with
  | zero =>
    simp
  | succ d =>
    have hbase : 0 ≤ 2 * S * M_prev := by nlinarith
    have hbase_ge2 : 2 ≤ 2 * S * M_prev := by nlinarith
    have hfactor : ∀ j : Fin (d + 1), |1 - ∑ i ∈ A j, z i| ≤ 2 * S * M_prev := fun j =>
      tarui_factor_magnitude_bound (A j) z S M_prev (fun i _ => hz i) hM (hcard j) hS
    have hprod_le : |∏ j : Fin (d + 1), (1 - ∑ i ∈ A j, z i)| ≤ (2 * S * M_prev) ^ (d + 1) := by
      rw [Finset.abs_prod]
      have hgen :
          ∀ (T : Finset (Fin (d + 1))),
            ∏ j ∈ T, |1 - ∑ i ∈ A j, z i| ≤ (2 * S * M_prev) ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hbase
      simpa using hgen Finset.univ
    have htri :
        |1 - ∏ j : Fin (d + 1), (1 - ∑ i ∈ A j, z i)| ≤
          1 + |∏ j : Fin (d + 1), (1 - ∑ i ∈ A j, z i)| := by
      have := abs_sub (1 : ℤ) (∏ j : Fin (d + 1), (1 - ∑ i ∈ A j, z i))
      simpa using this
    have hone_le : (1 : ℤ) ≤ (2 * S * M_prev) ^ (d + 1) :=
      one_le_pow₀ (by omega)
    have htwo_le : (2 : ℤ) ≤ 2 ^ (d + 1) := by
      have h1 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (d + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_pos d)
      simpa using h1
    have hpow_nonneg : 0 ≤ (2 * S * M_prev) ^ (d + 1) := pow_nonneg hbase _
    calc
      |1 - ∏ j : Fin (d + 1), (1 - ∑ i ∈ A j, z i)|
          ≤ 1 + (2 * S * M_prev) ^ (d + 1) := by linarith
      _ ≤ 2 * (2 * S * M_prev) ^ (d + 1) := by linarith
      _ ≤ 2 ^ (d + 1) * (2 * S * M_prev) ^ (d + 1) :=
          mul_le_mul_of_nonneg_right htwo_le hpow_nonneg
      _ = (4 * S * M_prev) ^ (d + 1) := by
          rw [← mul_pow]
          ring_nf

/-- Iterated depth-`ℓ` recurrence bound for Tarui layer magnitudes: if `B ≥ 1` and `d ≥ 1`,
the recurrence `M(0) = 1`, `M(ℓ + 1) = (B * M(ℓ)) ^ d` satisfies
`M(ℓ) ≤ B ^ (∑ j ∈ Finset.range ℓ, d ^ (j + 1))`. -/
def taruiDepthMag (B : ℤ) (d : ℕ) : ℕ → ℤ
  | 0 => 1
  | ℓ + 1 => (B * taruiDepthMag B d ℓ) ^ d

theorem tarui_depth_magnitude_bound (B : ℤ) (d ℓ : ℕ) :
    taruiDepthMag B d ℓ = B ^ (∑ j ∈ Finset.range ℓ, d ^ (j + 1)) := by
  induction ℓ with
  | zero => simp [taruiDepthMag]
  | succ ℓ ih =>
    simp only [taruiDepthMag, ih, Finset.sum_range_succ]
    rw [mul_pow, ← pow_mul, ← pow_add]
    congr 1
    have hsum :
        d + (∑ j ∈ Finset.range ℓ, d ^ (j + 1)) * d =
          ∑ j ∈ Finset.range ℓ, d ^ (j + 1) + d ^ (ℓ + 1) := by
      clear ih
      induction ℓ with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, add_mul]
        have hpow : d ^ (k + 1) * d = d ^ (k + 2) := by ring
        linarith
    exact hsum

/-! ## 3. DAG-Safe Error Composition and Odd-Prime Boolean-to-`{±1}` Encoding -/

/-- Combinatorial union-bound inequality for DAG-safe error composition on any finite domain:
the number of inputs where `agree` holds and neither error event (`err₁`, `err₂`) occurs is
at least `|agree| - |err₁| - |err₂|` (independent of circuit fan-out or child reuse). -/
theorem dag_error_composition_finset {ι : Type*} [DecidableEq ι] (Ω : Finset ι)
    (agree err₁ err₂ : ι → Prop) [DecidablePred agree] [DecidablePred err₁] [DecidablePred err₂] :
    ((Ω.filter agree).card : ℤ) - (Ω.filter err₁).card - (Ω.filter err₂).card ≤
      (Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)).card := by
  have hsub :
      Ω.filter agree ⊆
        (Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)) ∪
          ((Ω.filter err₁) ∪ (Ω.filter err₂)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases h1 : err₁ x
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h1⟩))
    · by_cases h2 : err₂ x
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hx.2, h1, h2⟩)
  have hcard1 :
      (Ω.filter agree).card ≤
        ((Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)) ∪
          ((Ω.filter err₁) ∪ (Ω.filter err₂))).card :=
    Finset.card_le_card hsub
  have hcard2 :
      ((Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)) ∪
        ((Ω.filter err₁) ∪ (Ω.filter err₂))).card ≤
      (Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)).card +
        ((Ω.filter err₁).card + (Ω.filter err₂).card) := by
    calc
      ((Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)) ∪
        ((Ω.filter err₁) ∪ (Ω.filter err₂))).card
          ≤ (Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)).card +
              ((Ω.filter err₁) ∪ (Ω.filter err₂)).card := Finset.card_union_le _ _
      _ ≤ (Ω.filter (fun x => agree x ∧ ¬err₁ x ∧ ¬err₂ x)).card +
            ((Ω.filter err₁).card + (Ω.filter err₂).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
  omega

/-- Theorem A error composition: if agreement is `≥ 1/2 + α`, bottom Sauer–Shelah error is
`≤ α / 4`, and middle Tarui error is `≤ α / 4`, then residual agreement is `≥ 1/2 + α / 2`. -/
theorem dag_error_composition_thmA (acc e₁ e₂ α : ℝ)
    (hacc : 1 / 2 + α ≤ acc) (he₁ : e₁ ≤ α / 4) (he₂ : e₂ ≤ α / 4) :
    1 / 2 + α / 2 ≤ acc - e₁ - e₂ := by
  linarith

/-- Theorem B error composition: if agreement is `≥ 1/2 + α`, bottom Sauer–Shelah error is
`≤ α / 3`, and Razborov–Smolensky error is `≤ α / 3`, then residual agreement is
`≥ 1/2 + α / 3`. -/
theorem dag_error_composition_thmB (acc e₁ e₂ α : ℝ)
    (hacc : 1 / 2 + α ≤ acc) (he₁ : e₁ ≤ α / 3) (he₂ : e₂ ≤ α / 3) :
    1 / 2 + α / 3 ≤ acc - e₁ - e₂ := by
  linarith

/-- Over `ZMod p` for any odd prime `p`, the affine map `b ↦ 1 - 2 * b` maps `0 ↦ 1`, `1 ↦ -1`,
and `1 ≠ -1`. -/
theorem odd_prime_boolean_to_pm1 (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    1 - 2 * (0 : ZMod p) = 1 ∧ 1 - 2 * (1 : ZMod p) = -1 ∧ (1 : ZMod p) ≠ -1 := by
  refine ⟨by ring, by ring, ?_⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have h11 : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = -1 + 1 := by rw [← h]
        _ = 0 := by ring
    rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
    exact h11
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  omega

/-! ## 4. Monomial Counting and Linear Cross-Rank Entry -/

/-- For all `s d : ℕ`, the sum of binomial coefficients `∑_{j=0}^{d} C(s, j)` is at most
`(s + 1) ^ d`. -/
theorem monomial_count_le (s d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), Nat.choose s j ≤ (s + 1) ^ d := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hstep : Nat.choose s (d + 1) ≤ s * Nat.choose s d := by
      have hmul : Nat.choose s (d + 1) * (d + 1) = Nat.choose s d * (s - d) :=
        Nat.choose_succ_right_eq s d
      have hle1 : Nat.choose s (d + 1) ≤ Nat.choose s (d + 1) * (d + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      have hle2 : Nat.choose s d * (s - d) ≤ Nat.choose s d * s :=
        Nat.mul_le_mul_left _ (Nat.sub_le s d)
      calc
        Nat.choose s (d + 1) ≤ Nat.choose s d * s := by omega
        _ = s * Nat.choose s d := Nat.mul_comm _ _
    have hmem : Nat.choose s d ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose s j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hchoose_le :
        Nat.choose s (d + 1) ≤ s * ∑ j ∈ Finset.range (d + 1), Nat.choose s j :=
      le_trans hstep (Nat.mul_le_mul_left s hmem)
    calc
      (∑ j ∈ Finset.range (d + 1), Nat.choose s j) + Nat.choose s (d + 1)
          ≤ (∑ j ∈ Finset.range (d + 1), Nat.choose s j) +
              s * ∑ j ∈ Finset.range (d + 1), Nat.choose s j :=
        Nat.add_le_add_left hchoose_le _
      _ = (s + 1) * ∑ j ∈ Finset.range (d + 1), Nat.choose s j := by ring
      _ ≤ (s + 1) * (s + 1) ^ d := Nat.mul_le_mul_left (s + 1) ih

/-- Exact log-rank identity for product-rank bounds:
`log₂((S * K + 1) ^ (d * D)) = (d * D) * log₂(S * K + 1)`. -/
theorem rank_product_bound (S K d D : ℕ) :
    Real.logb 2 ((((S * K + 1 : ℕ) : ℝ)) ^ (d * D)) =
      (d * D : ℝ) * Real.logb 2 ((S * K + 1 : ℕ) : ℝ) := by
  rw [Real.logb_pow, Nat.cast_mul]

/-- Linear cross-rank entry in the Sauer–Shelah log-rank bound: if `1 ≤ K ≤ (m + 1) ^ (r₀ + 2)`,
then `log₂ K ≤ (r₀ + 2) * log₂(m + 1)`. -/
theorem sauer_shelah_log_rank_linear (K m r₀ : ℕ) (hKpos : 1 ≤ K)
    (hK : K ≤ (m + 1) ^ (r₀ + 2)) :
    Real.logb 2 (K : ℝ) ≤ ((r₀ + 2 : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
  have hKreal : (K : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (r₀ + 2) := by
    exact_mod_cast hK
  have hpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hKpos)
  calc
    Real.logb 2 (K : ℝ)
        ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) ^ (r₀ + 2)) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hKreal
    _ = ((r₀ + 2 : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
      Real.logb_pow 2 ((m + 1 : ℕ) : ℝ) (r₀ + 2)

/-! ## 5. Theorem A & Theorem B Exponent Corollaries and Majority Fan-In Bound -/

/-- Theorem A (`THR ∘ AC⁰`) exponent positivity and depth-sum identity. -/
theorem thmA_thr_ac0_exponent (h : ℕ) :
    (0 : ℝ) < 1 / (4 * (2 * (h : ℝ) + 3)) ∧ (h + 2) + h + 1 = 2 * h + 3 := by
  constructor
  · positivity
  · omega

/-- Theorem A (`PTF ∘ PTF₂`) exponent positivity when `3 * γ + β < 1 / 4`. -/
theorem thmA_ptf_ptf2_exponent (γ β : ℝ) (h : 3 * γ + β < 1 / 4) :
    (0 : ℝ) < (1 / 4 - 3 * γ - β) / 3 := by
  linarith

/-- Theorem 2 (`AC⁰_h[p] ∘ PTF₂`) cross-rank exponent positivity when `β + 2 * δ < 1 / 2`. -/
theorem thmB_cross_rank_exponent (β δ : ℝ) (h : ℕ) (hbd : β + 2 * δ < 1 / 2) :
    (0 : ℝ) < (1 / 2 - β - 2 * δ) / ((h : ℝ) + 1) := by
  have hnum : (0 : ℝ) < 1 / 2 - β - 2 * δ := by linarith
  have hden : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  exact div_pos hnum hden

/-- Theorem B majority fan-in lower bound: combining discriminator-lemma advantage scaling
`α' = α / (2 * M)` with the cross-rank correlation bound
`(r₀ + 2) * L ≥ c_p * (α') ^ 2 * √n` yields
`M ^ 2 ≥ c_p * α ^ 2 * √n / (4 * (r₀ + 2) * L)`. -/
theorem thmB_maj_fanin_bound (α α' M c_p L n : ℝ) (r₀ : ℕ)
    (hM : 0 < M) (hL : 0 < L)
    (hα' : α' = α / (2 * M))
    (hbound : c_p * α' ^ 2 * Real.sqrt n ≤ ((r₀ : ℝ) + 2) * L) :
    c_p * α ^ 2 * Real.sqrt n / (4 * ((r₀ : ℝ) + 2) * L) ≤ M ^ 2 := by
  have hr : (0 : ℝ) < (r₀ : ℝ) + 2 := by positivity
  have hden : (0 : ℝ) < 4 * ((r₀ : ℝ) + 2) * L := by positivity
  rw [div_le_iff₀ hden]
  have hM2 : (0 : ℝ) < 4 * M ^ 2 := by positivity
  have hmul :
      c_p * (α / (2 * M)) ^ 2 * Real.sqrt n * (4 * M ^ 2) ≤
        ((r₀ : ℝ) + 2) * L * (4 * M ^ 2) := by
    rw [hα'] at hbound
    exact mul_le_mul_of_nonneg_right hbound (le_of_lt hM2)
  have hMne : M ≠ 0 := ne_of_gt hM
  have hlhs : c_p * (α / (2 * M)) ^ 2 * Real.sqrt n * (4 * M ^ 2) =
      c_p * α ^ 2 * Real.sqrt n := by
    field_simp
    ring
  have hrhs : ((r₀ : ℝ) + 2) * L * (4 * M ^ 2) =
      M ^ 2 * (4 * ((r₀ : ℝ) + 2) * L) := by
    ring
  linarith

end PtfAc0Ptf2IpP
