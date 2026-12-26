module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Core Algebraic & Combinatorial Lemmas for Depth-`d` Threshold & Symmetric Circuits

This file formalizes four core algebraic and combinatorial lemmas from
*Superlinear Wire Lower Bounds and Exponentially Faster SAT for Constant-Depth
Threshold and Symmetric Circuits*:

1. **Proposition 10 / 12 (LP Optimality of `β_d* = 1 - 2^(1-d)` & Wire Exponent `1 + 1/(2^(d-1)-1)`)**:
   Pure algebraic telescoping product bound `W^(2^(d-1) - 1) ≤ n^(2^(d-1))` and exact
   attainment at `x_k = W^(2^(k-2) / 2^(d-1))`.
2. **Lemma 18 (Exact Pell & Half Pell–Lucas Recurrence + Remaining Live Exponent Positivity)**:
   Closed-form identities `H_k = P_{k+1} + P_k = 3 P_k + P_{k-1}`, `2 ∑_{j=1}^k P_j = H_k - 1`,
   strict positivity of the denominator and remaining live exponent `1 - (H_k - 1) α_d(c₂)`,
   and concrete exact values at `d = 3, 4, 5, 6` for `c₂ = 2, 5/2, 3`.
3. **Lemma 6 / Lemma 8 Step 4 (Exact-XOR Mutually-Exclusive CarryOut Identity)**:
   Pairwise mutual exclusivity of the carry-generate/propagate events and exact `ZMod 2`
   identity for `1[X + Y ≥ 2^B]` when `X + Y < 2^(B + 1)`.
4. **Lemma 8 / Lemma 10 (Exact Layer-1 `SYM` / `MOD_m` `𝔽₂`-Factorization & Tie-Safe 1D-Bucketing)**:
   Exact rank-`≤ |Im(S_X)|` `𝔽₂`-sum decomposition and the tie-safe contiguous-block
   straddling uniqueness and boundary error bound `≤ max_b |I_b| / N`.
-/

namespace DepthDThresholdWires

open Finset BigOperators

/-! ## Section 1: Proposition 10 / 12 — LP Optimality of `β_d* = 1 - 2^(1-d)` -/

section Prop10LP

/-- Helper: sum of powers of 2 from `0` to `m - 1` is `2^m - 1`. -/
private lemma sum_two_pow_range (m : ℕ) :
    ∑ i ∈ range m, (2 : ℕ) ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Helper: weighted sum of the `W`-exponents across `k = 2 .. d - 1` plus `1` equals `2^(d-1) - 1`. -/
private lemma lp_weight_sum (d : ℕ) (hd : 3 ≤ d) :
    (∑ k ∈ Ico 2 d, 2 ^ (d - k)) + 1 = 2 ^ (d - 1) - 1 := by
  have hreindex : ∑ k ∈ Ico 2 d, 2 ^ (d - k) = ∑ j ∈ range (d - 2), 2 ^ (j + 1) := by
    refine Finset.sum_nbij (fun k => d - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico, mem_range] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [mem_coe, mem_range] at hj
      refine ⟨d - 1 - j, ?_, ?_⟩
      · simp only [mem_coe, mem_Ico]; omega
      · dsimp only; omega
    · intro k hk
      simp only [mem_Ico] at hk
      congr 1
      omega
  rw [hreindex]
  have hmul : ∑ j ∈ range (d - 2), 2 ^ (j + 1) = 2 * ∑ j ∈ range (d - 2), 2 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmul, sum_two_pow_range]
  have h1 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
  have h2 : 2 * 2 ^ (d - 2) = 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- Helper: telescoping product for the `x_i` factors in Proposition 10. -/
private lemma lp_x_telescoping (d : ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ Ico 2 d, 0 < x i) :
    (∏ k ∈ Ico 2 d, ((∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k))) *
      (∏ i ∈ Ico 2 d, x i) ^ 2 = 1 := by
  have hprod_div :
      ∏ k ∈ Ico 2 d, ((∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k)) =
      (∏ k ∈ Ico 2 d, (∏ i ∈ Ico 2 k, x i) ^ (2 ^ (d - k))) /
        (∏ k ∈ Ico 2 d, (x k) ^ (2 ^ (d - k))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => div_pow _ _ _
  rw [hprod_div]
  have hdenom_ne : (∏ k ∈ Ico 2 d, (x k) ^ (2 ^ (d - k))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero _ (hx k hk).ne'
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hdenom_ne]
  have hswap :
      ∏ k ∈ Ico 2 d, (∏ i ∈ Ico 2 k, x i) ^ (2 ^ (d - k)) =
      ∏ i ∈ Ico 2 d, (x i) ^ (∑ k ∈ Ico (i + 1) d, 2 ^ (d - k)) := by
    have h1 : ∀ k ∈ Ico 2 d,
        (∏ i ∈ Ico 2 k, x i) ^ (2 ^ (d - k)) =
        ∏ i ∈ Ico 2 d, if i < k then (x i) ^ (2 ^ (d - k)) else 1 := by
      intro k hk
      rw [← Finset.prod_pow, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i
      simp only [mem_Ico, mem_filter] at hk ⊢
      omega
    rw [Finset.prod_congr rfl h1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]
    refine congrArg (x i ^ ·) (Finset.sum_congr ?_ fun _ _ => rfl)
    ext k
    simp only [mem_Ico, mem_filter] at hi ⊢
    omega
  rw [hswap, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← pow_add]
  congr 1
  simp only [mem_Ico] at hi
  have hsum : ∑ k ∈ Ico (i + 1) d, 2 ^ (d - k) = ∑ j ∈ range (d - 1 - i), 2 ^ (j + 1) := by
    refine Finset.sum_nbij (fun k => d - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
    · intro j hj
      simp only [mem_coe, mem_range] at hj
      refine ⟨d - 1 - j, ?_, ?_⟩
      · simp only [mem_coe, mem_Ico]; omega
      · dsimp only; omega
    · intro k hk; simp only [mem_Ico] at hk; congr 1; omega
  rw [hsum]
  have hmul : ∑ j ∈ range (d - 1 - i), 2 ^ (j + 1) = 2 * ∑ j ∈ range (d - 1 - i), 2 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, sum_two_pow_range]
  have h1 : 1 ≤ 2 ^ (d - 1 - i) := Nat.one_le_two_pow
  have h2 : 2 * 2 ^ (d - 1 - i) = 2 ^ (d - i) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- Helper: product monotonicity on nonnegative reals. -/
private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

/-- **Proposition 10 (LP Optimality — Upper Bound)**:
For any `d ≥ 3`, `W > 0`, `n > 0`, and `x₂, ..., x_{d-1} > 0`, if
`W * (∏_{i=2}^{k-1} x_i) / x_k ≤ n` for all `2 ≤ k < d` and
`√W * ∏_{i=2}^{d-1} x_i ≤ n`, then `W^(2^(d-1) - 1) ≤ n^(2^(d-1))`. -/
theorem prop10_lp_wire_bound (d : ℕ) (hd : 3 ≤ d) (W n : ℝ) (hW : 0 < W) (hn : 0 < n)
    (x : ℕ → ℝ) (hx : ∀ i ∈ Ico 2 d, 0 < x i)
    (hstep : ∀ k ∈ Ico 2 d, W * (∏ i ∈ Ico 2 k, x i) / x k ≤ n)
    (htop : Real.sqrt W * (∏ i ∈ Ico 2 d, x i) ≤ n) :
    W ^ (2 ^ (d - 1) - 1) ≤ n ^ (2 ^ (d - 1)) := by
  have hprod_le :
      ∏ k ∈ Ico 2 d, (W * (∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k)) ≤
      ∏ k ∈ Ico 2 d, n ^ (2 ^ (d - k)) := by
    refine prod_le_prod_of_nonneg (Ico 2 d) _ _ ?_ ?_
    · intro k hk
      refine pow_nonneg ?_ _
      refine div_nonneg (mul_nonneg hW.le ?_) (hx k hk).le
      refine Finset.prod_nonneg fun i hi => (hx i ?_).le
      simp only [mem_Ico] at hi hk ⊢
      omega
    · intro k hk
      refine pow_le_pow_left₀ ?_ (hstep k hk) _
      refine div_nonneg (mul_nonneg hW.le ?_) (hx k hk).le
      refine Finset.prod_nonneg fun i hi => (hx i ?_).le
      simp only [mem_Ico] at hi hk ⊢
      omega
  have htop_sq : W * (∏ i ∈ Ico 2 d, x i) ^ 2 ≤ n ^ 2 := by
    have hnonneg : 0 ≤ Real.sqrt W * (∏ i ∈ Ico 2 d, x i) :=
      mul_nonneg (Real.sqrt_nonneg W) (Finset.prod_nonneg fun i hi => (hx i hi).le)
    have hsq := pow_le_pow_left₀ hnonneg htop 2
    rw [mul_pow, Real.sq_sqrt hW.le] at hsq
    exact hsq
  have htop_nonneg : 0 ≤ W * (∏ i ∈ Ico 2 d, x i) ^ 2 :=
    mul_nonneg hW.le (sq_nonneg _)
  have hn_prod_nonneg : 0 ≤ ∏ k ∈ Ico 2 d, n ^ (2 ^ (d - k)) :=
    Finset.prod_nonneg fun _ _ => pow_nonneg hn.le _
  have hcomb :
      (∏ k ∈ Ico 2 d, (W * (∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k))) *
        (W * (∏ i ∈ Ico 2 d, x i) ^ 2) ≤
      (∏ k ∈ Ico 2 d, n ^ (2 ^ (d - k))) * n ^ 2 :=
    mul_le_mul hprod_le htop_sq htop_nonneg hn_prod_nonneg
  have hlhs :
      (∏ k ∈ Ico 2 d, (W * (∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k))) *
        (W * (∏ i ∈ Ico 2 d, x i) ^ 2) = W ^ (2 ^ (d - 1) - 1) := by
    have hsplit :
        ∏ k ∈ Ico 2 d, (W * (∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k)) =
        (∏ k ∈ Ico 2 d, W ^ (2 ^ (d - k))) *
          (∏ k ∈ Ico 2 d, ((∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_div_assoc, mul_pow]
    rw [hsplit]
    calc
      ((∏ k ∈ Ico 2 d, W ^ (2 ^ (d - k))) *
          (∏ k ∈ Ico 2 d, ((∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k)))) *
          (W * (∏ i ∈ Ico 2 d, x i) ^ 2)
        = ((∏ k ∈ Ico 2 d, W ^ (2 ^ (d - k))) * W) *
          ((∏ k ∈ Ico 2 d, ((∏ i ∈ Ico 2 k, x i) / x k) ^ (2 ^ (d - k))) *
            (∏ i ∈ Ico 2 d, x i) ^ 2) := by ring
      _ = (W ^ ((∑ k ∈ Ico 2 d, 2 ^ (d - k)) + 1)) * 1 := by
          rw [lp_x_telescoping d x hx, Finset.prod_pow_eq_pow_sum, pow_succ]
      _ = W ^ (2 ^ (d - 1) - 1) := by
          rw [mul_one, lp_weight_sum d hd]
  have hrhs : (∏ k ∈ Ico 2 d, n ^ (2 ^ (d - k))) * n ^ 2 = n ^ (2 ^ (d - 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have hw := lp_weight_sum d hd
    have h2 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    omega
  rw [hlhs, hrhs] at hcomb
  exact hcomb

/-- **Proposition 10 (LP Optimality — Attainment)**:
When `W > 0`, `n > 0`, and `W^(2^(d-1) - 1) = n^(2^(d-1))`, choosing
`x k = W ^ ((2 ^ (k - 2) : ℝ) / (2 ^ (d - 1) : ℝ))` satisfies every constraint
with exact equality. -/
theorem prop10_lp_attainment (d : ℕ) (hd : 3 ≤ d) (W n : ℝ) (hW : 0 < W) (hn : 0 < n)
    (heq : W ^ (2 ^ (d - 1) - 1) = n ^ (2 ^ (d - 1))) :
    let x : ℕ → ℝ := fun k => W ^ ((2 ^ (k - 2) : ℝ) / (2 ^ (d - 1) : ℝ))
    (∀ i ∈ Ico 2 d, 0 < x i) ∧
    (∀ k ∈ Ico 2 d, W * (∏ i ∈ Ico 2 k, x i) / x k = n) ∧
    Real.sqrt W * (∏ i ∈ Ico 2 d, x i) = n := by
  intro x
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have h2d_ne : ((2 : ℝ) ^ (d - 1)) ≠ 0 := h2d_pos.ne'
  have hWn : W ^ (((2 ^ (d - 1) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) = n := by
    have h1 : (W ^ (((2 ^ (d - 1) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ))) ^ (2 ^ (d - 1)) =
        n ^ (2 ^ (d - 1)) := by
      rw [← Real.rpow_natCast (W ^ _), ← Real.rpow_mul hW.le]
      have hdiv : (((2 ^ (d - 1) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) * ((2 ^ (d - 1) : ℕ) : ℝ) =
          ((2 ^ (d - 1) - 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [hdiv, Real.rpow_natCast, heq]
    have hpow_inj : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ (2 ^ (d - 1)) = b ^ (2 ^ (d - 1)) → a = b := by
      intro a b ha hb hab
      have hpos : 0 < 2 ^ (d - 1) := Nat.pos_of_ne_zero (by positivity)
      exact (pow_left_inj₀ ha hb hpos.ne').mp hab
    exact hpow_inj _ _ (Real.rpow_nonneg hW.le _) hn.le h1
  have hprod_x : ∀ m : ℕ, 2 ≤ m →
      ∏ i ∈ Ico 2 m, x i = W ^ (((2 ^ (m - 2) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) := by
    intro m hm
    have hpow_prod : ∏ i ∈ Ico 2 m, x i =
        W ^ (∑ i ∈ Ico 2 m, (2 ^ (i - 2) : ℝ) / (2 ^ (d - 1) : ℝ)) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.prod_Ico_succ_top hm, ih, Finset.sum_Ico_succ_top hm,
            ← Real.rpow_add hW]
    rw [hpow_prod]
    congr 1
    rw [← Finset.sum_div]
    congr 1
    have hreindex : ∑ i ∈ Ico 2 m, (2 : ℝ) ^ (i - 2) = ∑ j ∈ range (m - 2), (2 : ℝ) ^ j := by
      refine Finset.sum_nbij (fun i => i - 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      · intro a ha b hb hab; simp only [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
      · intro j hj
        simp only [mem_coe, mem_range] at hj
        refine ⟨j + 2, ?_, ?_⟩
        · simp only [mem_coe, mem_Ico]; omega
        · dsimp only; omega
      · intro i _; rfl
    rw [hreindex]
    have hnat : ((∑ j ∈ range (m - 2), (2 : ℕ) ^ j : ℕ) : ℝ) = ((2 ^ (m - 2) - 1 : ℕ) : ℝ) := by
      rw [sum_two_pow_range]
    simpa using hnat
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    exact Real.rpow_pos_of_pos hW _
  · intro k hk
    simp only [mem_Ico] at hk
    rw [hprod_x k hk.1]
    calc
      W * W ^ (((2 ^ (k - 2) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) / x k
        = W ^ (1 : ℝ) * W ^ (((2 ^ (k - 2) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) /
            W ^ ((2 ^ (k - 2) : ℝ) / (2 ^ (d - 1) : ℝ)) := by
          rw [Real.rpow_one]
      _ = W ^ (1 + ((2 ^ (k - 2) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ) -
            (2 ^ (k - 2) : ℝ) / (2 ^ (d - 1) : ℝ)) := by
          rw [← Real.rpow_add hW, ← Real.rpow_sub hW]
      _ = W ^ (((2 ^ (d - 1) - 1 : ℕ) : ℝ) / (2 ^ (d - 1) : ℝ)) := by
          congr 1
          have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
          rw [Nat.cast_sub h1, Nat.cast_sub h2]
          push_cast
          field_simp
          ring
      _ = n := hWn
  · rw [hprod_x d (by omega), Real.sqrt_eq_rpow, ← Real.rpow_add hW, ← hWn]
    congr 1
    have h1 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    have hpow_rel : (2 : ℝ) ^ (d - 1) = 2 * (2 : ℝ) ^ (d - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    rw [hpow_rel]
    have h2dm2_ne : ((2 : ℝ) ^ (d - 2)) ≠ 0 := by positivity
    field_simp
    ring

end Prop10LP

/-! ## Section 2: Lemma 18 — Exact Pell & Half Pell–Lucas Recurrence -/

section Lemma18Pell

/-- Pell numbers: `P₀ = 0`, `P₁ = 1`, `P_{k+2} = 2 P_{k+1} + P_k`. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pell (k + 1) + pell k

/-- Half Pell–Lucas numbers: `H₀ = 1`, `H₁ = 3`, `H_{k+2} = 2 H_{k+1} + H_k`. -/
def halfPellLucas : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k + 2 => 2 * halfPellLucas (k + 1) + halfPellLucas k

@[simp] lemma pell_zero : pell 0 = 0 := rfl
@[simp] lemma pell_one : pell 1 = 1 := rfl
lemma pell_succ_succ (k : ℕ) : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl

@[simp] lemma halfPellLucas_zero : halfPellLucas 0 = 1 := rfl
@[simp] lemma halfPellLucas_one : halfPellLucas 1 = 3 := rfl
lemma halfPellLucas_succ_succ (k : ℕ) :
    halfPellLucas (k + 2) = 2 * halfPellLucas (k + 1) + halfPellLucas k := rfl

/-- `H_k = P_{k+1} + P_k` for all `k ≥ 0`. -/
theorem halfPellLucas_eq_pell_add (k : ℕ) :
    halfPellLucas k = pell (k + 1) + pell k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [halfPellLucas_succ_succ, ih (k + 1) (by omega), ih k (by omega),
          pell_succ_succ (k + 1), pell_succ_succ k]
      ring

/-- `H_k = 3 P_k + P_{k-1}` for all `k ≥ 1`. -/
theorem halfPellLucas_eq_pell (k : ℕ) (hk : 1 ≤ k) :
    halfPellLucas k = 3 * pell k + pell (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [halfPellLucas_eq_pell_add, pell_succ_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- `P_k ≥ 1` for all `k ≥ 1`. -/
lemma pell_pos (k : ℕ) (hk : 1 ≤ k) : 0 < pell k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pell_succ_succ]
    omega

/-- `H_k ≥ 3` for all `k ≥ 1`. -/
lemma three_le_halfPellLucas (k : ℕ) (hk : 1 ≤ k) : 3 ≤ halfPellLucas k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [halfPellLucas_succ_succ]
    omega

/-- `2 ∑_{j=1}^k P_j = H_k - 1` for all `k ≥ 0`. -/
theorem pell_sum_identity (k : ℕ) :
    2 * ∑ j ∈ Icc 1 k, pell j = halfPellLucas k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have hstep : halfPellLucas (k + 1) = halfPellLucas k + 2 * pell (k + 1) := by
      rw [halfPellLucas_eq_pell_add (k + 1), halfPellLucas_eq_pell_add k, pell_succ_succ]
      ring
    have hge1 : 1 ≤ halfPellLucas k := by
      cases k with
      | zero => simp
      | succ m => have := three_le_halfPellLucas (m + 1) (by omega); omega
    omega

/-- The Pell / half Pell–Lucas wire exponent `α_{k+2}(c₂) = (c₂ - 1) / (c₂ (H_k - 1) - P_k + 1)`. -/
noncomputable def pellAlpha (k : ℕ) (c₂ : ℝ) : ℝ :=
  (c₂ - 1) / (c₂ * ((halfPellLucas k : ℝ) - 1) - (pell k : ℝ) + 1)

/-- **Lemma 18 (Denominator Positivity and Remaining Live Exponent Positivity)**:
For any real `c₂ > 1` and `k ≥ 1`, letting `α = (c₂ - 1) / (c₂ (H_k - 1) - P_k + 1)`,
the denominator is strictly positive and
`1 - (H_k - 1) α = P_{k+1} / (c₂ (H_k - 1) - P_k + 1) > 0`. -/
theorem remaining_live_exponent_pos (k : ℕ) (hk : 1 ≤ k) (c₂ : ℝ) (hc₂ : 1 < c₂) :
    let denom := c₂ * ((halfPellLucas k : ℝ) - 1) - (pell k : ℝ) + 1
    let α := pellAlpha k c₂
    0 < denom ∧
    1 - ((halfPellLucas k : ℝ) - 1) * α = (pell (k + 1) : ℝ) / denom ∧
    0 < 1 - ((halfPellLucas k : ℝ) - 1) * α := by
  intro denom α
  have hH_eq : (halfPellLucas k : ℝ) = (pell (k + 1) : ℝ) + (pell k : ℝ) := by
    exact_mod_cast halfPellLucas_eq_pell_add k
  have hH3 : (3 : ℝ) ≤ (halfPellLucas k : ℝ) := by
    exact_mod_cast three_le_halfPellLucas k hk
  have hP_pos : (0 : ℝ) < (pell (k + 1) : ℝ) := by
    exact_mod_cast pell_pos (k + 1) (by omega)
  have hdenom_eq : denom = (c₂ - 1) * ((halfPellLucas k : ℝ) - 1) + (pell (k + 1) : ℝ) := by
    dsimp only [denom]
    linarith
  have hdenom_pos : 0 < denom := by
    rw [hdenom_eq]
    have h1 : 0 < (c₂ - 1) * ((halfPellLucas k : ℝ) - 1) := by nlinarith
    linarith
  have hrem_eq : 1 - ((halfPellLucas k : ℝ) - 1) * α = (pell (k + 1) : ℝ) / denom := by
    dsimp only [α, pellAlpha]
    have hne : denom ≠ 0 := hdenom_pos.ne'
    change 1 - ((halfPellLucas k : ℝ) - 1) * ((c₂ - 1) / denom) = (pell (k + 1) : ℝ) / denom
    field_simp [hne]
    linarith [hdenom_eq]
  refine ⟨hdenom_pos, hrem_eq, ?_⟩
  rw [hrem_eq]
  exact div_pos hP_pos hdenom_pos

/-- Concrete exact values of `α_d(c₂)` at `d = 3, 4, 5, 6` (`k = 1, 2, 3, 4`)
for `c₂ = 2, 5/2, 3` (Corollary 7). -/
theorem pellAlpha_concrete_values :
    pellAlpha 1 2 = 1 / 4 ∧
    pellAlpha 1 (5 / 2) = 3 / 10 ∧
    pellAlpha 1 3 = 1 / 3 ∧
    pellAlpha 2 2 = 1 / 11 ∧
    pellAlpha 2 (5 / 2) = 3 / 28 ∧
    pellAlpha 2 3 = 2 / 17 ∧
    pellAlpha 3 2 = 1 / 28 ∧
    pellAlpha 3 (5 / 2) = 1 / 24 ∧
    pellAlpha 3 3 = 1 / 22 ∧
    pellAlpha 4 2 = 1 / 69 := by
  have hP1 : pell 1 = 1 := rfl
  have hP2 : pell 2 = 2 := rfl
  have hP3 : pell 3 = 5 := rfl
  have hP4 : pell 4 = 12 := rfl
  have hH1 : halfPellLucas 1 = 3 := rfl
  have hH2 : halfPellLucas 2 = 7 := rfl
  have hH3 : halfPellLucas 3 = 17 := rfl
  have hH4 : halfPellLucas 4 = 41 := rfl
  simp only [pellAlpha, hP1, hP2, hP3, hP4, hH1, hH2, hH3, hH4]
  norm_num

end Lemma18Pell

/-! ## Section 3: Lemma 6 / Lemma 8 Step 4 — Exact-XOR Mutually-Exclusive CarryOut -/

section CarryOut

/-- Carry-generate bit at position `i`: `g_i = X_i ∧ Y_i`. -/
def bitGen (X Y i : ℕ) : Bool :=
  X.testBit i && Y.testBit i

/-- Carry-propagate bit at position `i`: `p_i = X_i ⊕ Y_i`. -/
def bitProp (X Y i : ℕ) : Bool :=
  xor (X.testBit i) (Y.testBit i)

/-- Carry-generate-and-propagate event `E_i = g_i ∧ ⋀_{j=i+1}^{B-1} p_j`. -/
def carryEvent (X Y B i : ℕ) : Bool :=
  bitGen X Y i && (List.range B).all (fun j => decide (j ≤ i) || bitProp X Y j)

lemma carryEvent_eq_true_iff (X Y B i : ℕ) :
    carryEvent X Y B i = true ↔
      bitGen X Y i = true ∧ ∀ j, i < j → j < B → bitProp X Y j = true := by
  simp only [carryEvent, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hg, hp⟩
    refine ⟨hg, fun j hij hjB => ?_⟩
    rcases hp j hjB with hle | hpr
    · omega
    · exact hpr
  · rintro ⟨hg, hp⟩
    refine ⟨hg, fun j hjB => ?_⟩
    by_cases hle : j ≤ i
    · exact Or.inl hle
    · exact Or.inr (hp j (by omega) hjB)

lemma bitGen_and_bitProp_false (X Y i : ℕ) :
    ¬ (bitGen X Y i = true ∧ bitProp X Y i = true) := by
  unfold bitGen bitProp
  cases X.testBit i <;> cases Y.testBit i <;> decide

/-- The events `E_i` (`0 ≤ i < B`) are pairwise mutually exclusive. -/
theorem carryEvent_pairwise_disjoint (X Y B : ℕ) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < B) (hi₂ : i₂ < B) (hne : i₁ ≠ i₂) :
    ¬ (carryEvent X Y B i₁ = true ∧ carryEvent X Y B i₂ = true) := by
  rintro ⟨h1, h2⟩
  rw [carryEvent_eq_true_iff] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact bitGen_and_bitProp_false X Y i₂ ⟨h2.1, h1.2 i₂ hlt hi₂⟩
  · exact bitGen_and_bitProp_false X Y i₁ ⟨h1.1, h2.2 i₁ hgt hi₁⟩

/-- Helper: splitting `X % 2^(B+1)` into `X % 2^B` and bit `B`. -/
private lemma mod_two_pow_succ_eq (X B : ℕ) :
    X % 2 ^ (B + 1) = X % 2 ^ B + (if X.testBit B then 2 ^ B else 0) := by
  have hbit : X.testBit B = decide ((X / 2 ^ B) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [hbit]
  have hdiv : X % 2 ^ (B + 1) = X % 2 ^ B + 2 ^ B * ((X / 2 ^ B) % 2) := by
    rw [pow_succ, Nat.mod_mul]
  rw [hdiv]
  rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ B) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact characterization of the carry-out of the lower `B` bits. -/
theorem lower_carry_iff_exists (B X Y : ℕ) :
    2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B ↔ ∃ i < B, carryEvent X Y B i = true := by
  induction B with
  | zero =>
    simp [Nat.mod_one]
  | succ B ih =>
    have hX := mod_two_pow_succ_eq X B
    have hY := mod_two_pow_succ_eq Y B
    have hXm : X % 2 ^ B < 2 ^ B := Nat.mod_lt X (by positivity)
    have hYm : Y % 2 ^ B < 2 ^ B := Nat.mod_lt Y (by positivity)
    have hpow : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by ring
    constructor
    · intro hge
      rw [hX, hY, hpow] at hge
      cases hx : X.testBit B <;> cases hy : Y.testBit B
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hge
        omega
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hge
        have hlow : 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := by omega
        obtain ⟨i, hi, hev⟩ := ih.mp hlow
        refine ⟨i, by omega, ?_⟩
        rw [carryEvent_eq_true_iff] at hev ⊢
        refine ⟨hev.1, fun j hij hjB => ?_⟩
        by_cases hjB' : j = B
        · subst hjB'; simp [bitProp, hx, hy]
        · exact hev.2 j hij (by omega)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hge
        have hlow : 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := by omega
        obtain ⟨i, hi, hev⟩ := ih.mp hlow
        refine ⟨i, by omega, ?_⟩
        rw [carryEvent_eq_true_iff] at hev ⊢
        refine ⟨hev.1, fun j hij hjB => ?_⟩
        by_cases hjB' : j = B
        · subst hjB'; simp [bitProp, hx, hy]
        · exact hev.2 j hij (by omega)
      · refine ⟨B, by omega, ?_⟩
        rw [carryEvent_eq_true_iff]
        refine ⟨by simp [bitGen, hx, hy], fun j hj1 hj2 => by omega⟩
    · rintro ⟨i, hi, hev⟩
      rw [hX, hY, hpow]
      rw [carryEvent_eq_true_iff] at hev
      by_cases hiB : i = B
      · subst hiB
        unfold bitGen at hev
        simp only [Bool.and_eq_true] at hev
        simp only [hev.1.1, hev.1.2, ↓reduceIte]
        omega
      · have hi' : i < B := by omega
        have hpB : bitProp X Y B = true := hev.2 B hi' (by omega)
        have hev' : carryEvent X Y B i = true := by
          rw [carryEvent_eq_true_iff]
          exact ⟨hev.1, fun j hij hjB => hev.2 j hij (by omega)⟩
        have hlow : 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := ih.mpr ⟨i, hi', hev'⟩
        unfold bitProp at hpB
        cases hx : X.testBit B <;> cases hy : Y.testBit B <;> simp_all <;> omega

/-- When `X + Y < 2^(B+1)`, the events `X_B = 1`, `Y_B = 1`, and `E_i` (`0 ≤ i < B`)
are pairwise mutually exclusive. -/
theorem carryOut_all_events_disjoint (B X Y : ℕ) (hsum : X + Y < 2 ^ (B + 1)) :
    ¬ (X.testBit B = true ∧ Y.testBit B = true) ∧
    (∀ i < B, ¬ (X.testBit B = true ∧ carryEvent X Y B i = true)) ∧
    (∀ i < B, ¬ (Y.testBit B = true ∧ carryEvent X Y B i = true)) ∧
    (∀ i₁ < B, ∀ i₂ < B, i₁ ≠ i₂ →
      ¬ (carryEvent X Y B i₁ = true ∧ carryEvent X Y B i₂ = true)) := by
  have hXlt : X < 2 ^ (B + 1) := by omega
  have hYlt : Y < 2 ^ (B + 1) := by omega
  have hX : X = X % 2 ^ B + (if X.testBit B then 2 ^ B else 0) := by
    simpa [Nat.mod_eq_of_lt hXlt] using mod_two_pow_succ_eq X B
  have hY : Y = Y % 2 ^ B + (if Y.testBit B then 2 ^ B else 0) := by
    simpa [Nat.mod_eq_of_lt hYlt] using mod_two_pow_succ_eq Y B
  have hpow : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by ring
  refine ⟨?_, ?_, ?_, fun i₁ hi₁ i₂ hi₂ hne => carryEvent_pairwise_disjoint X Y B hi₁ hi₂ hne⟩
  · rintro ⟨hx, hy⟩
    rw [hx] at hX; rw [hy] at hY
    simp only [↓reduceIte] at hX hY
    omega
  · intro i hi ⟨hx, hev⟩
    have hlow : 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := (lower_carry_iff_exists B X Y).mpr ⟨i, hi, hev⟩
    rw [hx] at hX
    simp only [↓reduceIte] at hX
    omega
  · intro i hi ⟨hy, hev⟩
    have hlow : 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := (lower_carry_iff_exists B X Y).mpr ⟨i, hi, hev⟩
    rw [hy] at hY
    simp only [↓reduceIte] at hY
    omega

/-- Helper: sum in `ZMod 2` of pairwise disjoint Boolean indicators equals `1` iff one holds. -/
private lemma sum_zmod2_of_pairwise_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Bool) (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ (P a = true ∧ P b = true)) :
    (∑ i ∈ s, if P i then (1 : ZMod 2) else 0) = if ∃ i ∈ s, P i = true then 1 else 0 := by
  by_cases hex : ∃ i ∈ s, P i = true
  · obtain ⟨i₀, hi₀, hPi₀⟩ := hex
    have hex' : ∃ i ∈ s, P i = true := ⟨i₀, hi₀, hPi₀⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp [hPi₀]
    · intro j hj hne
      have hPj : P j = false := by
        cases h : P j
        · rfl
        · exfalso; exact hdisj j hj i₀ hi₀ hne ⟨h, hPi₀⟩
      simp [hPj]
    · intro hnot; exact absurd hi₀ hnot
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hPi : P i = false := by
      cases h : P i
      · rfl
      · exfalso; exact hex ⟨i, hi, h⟩
    simp [hPi]

/-- **Lemma 6 / Lemma 8 Step 4 (Exact-XOR Mutually-Exclusive CarryOut Identity over `𝔽₂`)**:
For any `B : ℕ` and `X, Y : ℕ` with `X + Y < 2^(B+1)`,
`(X_B : ZMod 2) + (Y_B : ZMod 2) + ∑_{i=0}^{B-1} (E_i : ZMod 2) = 1[X + Y ≥ 2^B]`. -/
theorem carryOut_zmod2_eq_indicator (B X Y : ℕ) (hsum : X + Y < 2 ^ (B + 1)) :
    (if X.testBit B then (1 : ZMod 2) else 0) +
    (if Y.testBit B then (1 : ZMod 2) else 0) +
    (∑ i ∈ range B, if carryEvent X Y B i then (1 : ZMod 2) else 0) =
    if 2 ^ B ≤ X + Y then (1 : ZMod 2) else 0 := by
  have hdisj := carryOut_all_events_disjoint B X Y hsum
  have hsumE : (∑ i ∈ range B, if carryEvent X Y B i then (1 : ZMod 2) else 0) =
      if 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B then 1 else 0 := by
    rw [sum_zmod2_of_pairwise_disjoint (range B) (carryEvent X Y B)
      (fun a ha b hb hne => carryEvent_pairwise_disjoint X Y B (mem_range.mp ha) (mem_range.mp hb) hne)]
    have hiff : (∃ i ∈ range B, carryEvent X Y B i = true) ↔ 2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B := by
      rw [lower_carry_iff_exists]
      simp only [mem_range]
    simp only [hiff]
  rw [hsumE]
  have hXlt : X < 2 ^ (B + 1) := by omega
  have hYlt : Y < 2 ^ (B + 1) := by omega
  have hX : X = X % 2 ^ B + (if X.testBit B then 2 ^ B else 0) := by
    simpa [Nat.mod_eq_of_lt hXlt] using mod_two_pow_succ_eq X B
  have hY : Y = Y % 2 ^ B + (if Y.testBit B then 2 ^ B else 0) := by
    simpa [Nat.mod_eq_of_lt hYlt] using mod_two_pow_succ_eq Y B
  have hpow : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by ring
  cases hx : X.testBit B <;> cases hy : Y.testBit B
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hX hY ⊢
    have heq : X + Y = X % 2 ^ B + Y % 2 ^ B := by omega
    rw [heq]
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hX hY ⊢
    have hnotlow : ¬ (2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B) := by omega
    have hge : 2 ^ B ≤ X + Y := by omega
    simp [hnotlow, hge]
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero] at hX hY ⊢
    have hnotlow : ¬ (2 ^ B ≤ X % 2 ^ B + Y % 2 ^ B) := by omega
    have hge : 2 ^ B ≤ X + Y := by omega
    simp [hnotlow, hge]
  · exfalso; exact hdisj.1 ⟨hx, hy⟩

/-- **Corollary (One-sided `X < 2^B` CarryOut Identity)**:
When `X < 2^B` and `X + Y < 2^(B+1)`, `E_B := (Y_B = 1)` and `E_i` (`0 ≤ i < B`)
are pairwise mutually exclusive and their `𝔽₂`-sum equals `1[X + Y ≥ 2^B]`. -/
theorem carryOut_zmod2_of_lt (B X Y : ℕ) (hX : X < 2 ^ B) (hsum : X + Y < 2 ^ (B + 1)) :
    (∀ i < B, ¬ (Y.testBit B = true ∧ carryEvent X Y B i = true)) ∧
    (∀ i₁ < B, ∀ i₂ < B, i₁ ≠ i₂ →
      ¬ (carryEvent X Y B i₁ = true ∧ carryEvent X Y B i₂ = true)) ∧
    ((if Y.testBit B then (1 : ZMod 2) else 0) +
      (∑ i ∈ range B, if carryEvent X Y B i then (1 : ZMod 2) else 0) =
      if 2 ^ B ≤ X + Y then (1 : ZMod 2) else 0) := by
  have hdisj := carryOut_all_events_disjoint B X Y hsum
  have hXB : X.testBit B = false := Nat.testBit_lt_two_pow hX
  have hmain := carryOut_zmod2_eq_indicator B X Y hsum
  rw [hXB] at hmain
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmain
  exact ⟨hdisj.2.2.1, hdisj.2.2.2, hmain⟩

end CarryOut

/-! ## Section 4: Lemma 8 / Lemma 10 — Layer-1 `SYM`/`MOD_m` Factorization & 1D-Bucketing -/

section Layer1AndBucketing

/-- **Lemma 8 / Lemma 10 (Exact Layer-1 `SYM` / `MOD_m` `𝔽₂`-Factorization)**:
For any additive monoid `M`, any `S_X : α → M`, `S_Y : β → M`, `f : M → ZMod 2`,
and any finite image `V : Finset M` containing `S_X x`,
`f (S_X x + S_Y y) = ∑_{v ∈ V} 1[S_X x = v] · f(v + S_Y y)` over `𝔽₂`. -/
theorem layer1_sym_f2_factorization {α β M : Type*} [Add M] [DecidableEq M]
    (S_X : α → M) (S_Y : β → M) (f : M → ZMod 2) (V : Finset M)
    (x : α) (hx : S_X x ∈ V) (y : β) :
    f (S_X x + S_Y y) = ∑ v ∈ V, (if S_X x = v then (1 : ZMod 2) else 0) * f (v + S_Y y) := by
  rw [Finset.sum_eq_single (S_X x)]
  · simp
  · intro v _ hne
    simp [hne.symm]
  · intro hnot; exact absurd hx hnot

/-- Specialization to finite input domain `α`: exact rank `≤ |(Finset.univ.image S_X)|`. -/
theorem layer1_sym_f2_factorization_image {α β M : Type*} [Fintype α] [Add M] [DecidableEq M]
    (S_X : α → M) (S_Y : β → M) (f : M → ZMod 2) (x : α) (y : β) :
    f (S_X x + S_Y y) =
      ∑ v ∈ Finset.univ.image S_X, (if S_X x = v then (1 : ZMod 2) else 0) * f (v + S_Y y) :=
  layer1_sym_f2_factorization S_X S_Y f (Finset.univ.image S_X) x
    (Finset.mem_image_of_mem S_X (Finset.mem_univ x)) y

/-- Specialization to `MOD_m` gates (`M = ZMod m`): exact rank `≤ m`. -/
theorem layer1_mod_f2_factorization {α β : Type*} {m : ℕ} [NeZero m]
    (S_X : α → ZMod m) (S_Y : β → ZMod m) (f : ZMod m → ZMod 2) (x : α) (y : β) :
    f (S_X x + S_Y y) =
      ∑ v : ZMod m, (if S_X x = v then (1 : ZMod 2) else 0) * f (v + S_Y y) :=
  layer1_sym_f2_factorization S_X S_Y f Finset.univ x (Finset.mem_univ _) y

/-- A block `I ⊆ Fin N` is *contiguous* (order-convex) if whenever `i, j ∈ I` and
`i ≤ l ≤ j`, we have `l ∈ I`. -/
def IsContiguousBlock {N : ℕ} (I : Finset (Fin N)) : Prop :=
  ∀ ⦃i j l : Fin N⦄, i ∈ I → j ∈ I → i ≤ l → l ≤ j → l ∈ I

/-- A block `I ⊆ Fin N` *straddles* threshold `τ` with respect to `a : Fin N → ℝ`
if it contains both an element with `a i < τ` and an element with `τ ≤ a j`. -/
def IsStraddlingBlock {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (I : Finset (Fin N)) : Prop :=
  (∃ i ∈ I, a i < τ) ∧ (∃ j ∈ I, τ ≤ a j)

/-- **Lemma 8 / Lemma 10 (Tie-Safe 1D-Bucketing Uniqueness)**:
For any monotone non-decreasing array `a : Fin N → ℝ` and any family of pairwise
disjoint contiguous blocks `I : Fin B → Finset (Fin N)`, for every threshold `τ : ℝ`,
**at most one** block `I b` straddles `τ`. -/
theorem at_most_one_straddling_block {N B : ℕ} (a : Fin N → ℝ) (ha : Monotone a)
    (I : Fin B → Finset (Fin N))
    (hdisj : Pairwise fun b₁ b₂ => Disjoint (I b₁) (I b₂))
    (hcontig : ∀ b, IsContiguousBlock (I b))
    (τ : ℝ) :
    ∀ b₁ b₂, IsStraddlingBlock a τ (I b₁) → IsStraddlingBlock a τ (I b₂) → b₁ = b₂ := by
  intro b₁ b₂ ⟨⟨i₁, hi₁, hlt₁⟩, ⟨j₁, hj₁, hge₁⟩⟩ ⟨⟨i₂, hi₂, hlt₂⟩, ⟨j₂, hj₂, hge₂⟩⟩
  by_contra hne
  have h12 : i₁ < j₂ := by
    by_contra hle
    push Not at hle
    linarith [ha hle]
  have h21 : i₂ < j₁ := by
    by_contra hle
    push Not at hle
    linarith [ha hle]
  rcases le_total i₁ i₂ with hle | hle
  · have hi₂_in_b₁ : i₂ ∈ I b₁ := hcontig b₁ hi₁ hj₁ hle h21.le
    exact Finset.disjoint_left.mp (hdisj hne) hi₂_in_b₁ hi₂
  · have hi₁_in_b₂ : i₁ ∈ I b₂ := hcontig b₂ hi₂ hj₂ hle h12.le
    exact Finset.disjoint_left.mp (hdisj hne) hi₁ hi₁_in_b₂

/-- **Lemma 8 / Lemma 10 (Tie-Safe 1D-Bucketing Boundary Error Bound)**:
For any monotone non-decreasing array `a : Fin N → ℝ` (`N > 0`) partitioned into
pairwise disjoint contiguous blocks `I : Fin B → Finset (Fin N)`, for every
threshold `τ : ℝ`, there exists a block-constant Boolean approximation `approx : Fin N → Bool`
(constant on each `I b`) whose disagreement fraction with `x ↦ (τ ≤ a x)` is at most
`(max_b |I_b|) / N`. -/
theorem tie_safe_bucketing_error_bound {N B : ℕ} (_hN : 0 < N)
    (a : Fin N → ℝ) (ha : Monotone a)
    (I : Fin B → Finset (Fin N))
    (hdisj : Pairwise fun b₁ b₂ => Disjoint (I b₁) (I b₂))
    (hcover : ∀ x : Fin N, ∃ b : Fin B, x ∈ I b)
    (hcontig : ∀ b, IsContiguousBlock (I b))
    (τ : ℝ) :
    ∃ approx : Fin N → Bool,
      (∀ b, ∀ x ∈ I b, ∀ y ∈ I b, approx x = approx y) ∧
      ((Finset.univ.filter (fun x => approx x ≠ decide (τ ≤ a x))).card : ℝ) / (N : ℝ) ≤
        ((Finset.univ.sup (fun b => (I b).card) : ℕ) : ℝ) / (N : ℝ) := by
  classical
  let blockOf : Fin N → Fin B := fun x => Classical.choose (hcover x)
  have hmem_blockOf : ∀ x, x ∈ I (blockOf x) := fun x => Classical.choose_spec (hcover x)
  have hblockOf_eq : ∀ b x, x ∈ I b → blockOf x = b := by
    intro b x hxb
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hmem_blockOf x) hxb
  let approx : Fin N → Bool := fun x => decide (∀ y ∈ I (blockOf x), τ ≤ a y)
  refine ⟨approx, ?_, ?_⟩
  · intro b x hx y hy
    simp only [approx, hblockOf_eq b x hx, hblockOf_eq b y hy]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    norm_cast
    by_cases hstrad : ∃ b : Fin B, IsStraddlingBlock a τ (I b)
    · obtain ⟨b₀, hb₀⟩ := hstrad
      have hsub : Finset.univ.filter (fun x => approx x ≠ decide (τ ≤ a x)) ⊆ I b₀ := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        have hstrad_x : IsStraddlingBlock a τ (I (blockOf x)) := by
          by_cases hax : τ ≤ a x
          · refine ⟨?_, ⟨x, hmem_blockOf x, hax⟩⟩
            by_contra hnot
            push Not at hnot
            have happ : approx x = true := by
              simp only [approx, decide_eq_true_eq]
              exact hnot
            simp [happ, hax] at hx
          · push Not at hax
            have happ : approx x = false := by
              simp only [approx, decide_eq_false_iff_not]
              intro hall
              linarith [hall x (hmem_blockOf x)]
            have hdec : decide (τ ≤ a x) = false := by
              simp [not_le.mpr hax]
            exact absurd (by rw [happ, hdec]) hx
        have heq : blockOf x = b₀ :=
          at_most_one_straddling_block a ha I hdisj hcontig τ (blockOf x) b₀ hstrad_x hb₀
        rw [← heq]
        exact hmem_blockOf x
      calc
        (Finset.univ.filter (fun x => approx x ≠ decide (τ ≤ a x))).card
          ≤ (I b₀).card := Finset.card_le_card hsub
        _ ≤ Finset.univ.sup (fun b => (I b).card) :=
          Finset.le_sup (f := fun b => (I b).card) (Finset.mem_univ b₀)
    · have hempty : Finset.univ.filter (fun x => approx x ≠ decide (τ ≤ a x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        push Not
        by_cases hax : τ ≤ a x
        · have hall : ∀ y ∈ I (blockOf x), τ ≤ a y := by
            intro y hy
            by_contra hlt
            push Not at hlt
            exact hstrad ⟨blockOf x, ⟨⟨y, hy, hlt⟩, ⟨x, hmem_blockOf x, hax⟩⟩⟩
          simp [approx, hax]
          exact hall
        · push Not at hax
          have hnotall : ¬ (∀ y ∈ I (blockOf x), τ ≤ a y) := by
            intro hall; linarith [hall x (hmem_blockOf x)]
          simp [approx, hnotall, not_le.mpr hax]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

end Layer1AndBucketing

end DepthDThresholdWires
