module

public import Thm12_Inst

/-!
# Theorem 12: numerical lemmas of the regime

* `Thm12.rOf` is the codimension budget of a scale, and `Thm12.rOf_spec` says it
  is large enough for `Thm12.Data.cfg_data'`'s hypothesis `hdir`, while
  `Thm12.rOf_le` bounds it by an explicit expression.
* `Thm12.iSc` chooses the scale of a set of address bits, with `Thm12.iSc_le`
  (the set is inside the weight window of its scale) and `Thm12.iSc_next`
  (the next scale is too coarse).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

/-- The codimension budget of a scale with low-weight threshold `w + 1`. -/
def rOf (n w : ℕ) : ℕ :=
  ⌈((w : ℝ) + (w : ℝ) * Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ))) / Real.log 2⌉₊ + 1

/-- `2 ^ rOf` beats the number of low-weight directions. -/
theorem rOf_spec (n w : ℕ) (hw : 1 ≤ w) :
    Real.exp (w : ℕ) * ((((n : ℕ) : ℝ) + ((w : ℕ) : ℝ)) / ((w : ℕ) : ℝ)) ^ w <
      2 ^ rOf n w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hbase : (1 : ℝ) ≤ ((n : ℝ) + (w : ℝ)) / (w : ℝ) := by
    rw [le_div_iff₀ hw0]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hlog : 0 ≤ Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ)) := Real.log_nonneg hbase
  set T : ℝ := (w : ℝ) + (w : ℝ) * Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ)) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hpow : Real.exp (w : ℕ) * ((((n : ℕ) : ℝ) + ((w : ℕ) : ℝ)) / ((w : ℕ) : ℝ)) ^ w =
      Real.exp T := by
    rw [hT, Real.exp_add]
    congr 1
    rw [← Real.rpow_natCast (((n : ℝ) + (w : ℝ)) / (w : ℝ)) w,
      Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [hpow]
  have hK : T / Real.log 2 ≤ (⌈T / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : T ≤ (⌈T / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ hlog2] at hK
    exact hK
  calc Real.exp T ≤ Real.exp ((⌈T / Real.log 2⌉₊ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
    _ = 2 ^ (⌈T / Real.log 2⌉₊ : ℕ) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    _ < 2 ^ rOf n w := by
        refine pow_lt_pow_right₀ one_lt_two ?_
        rw [hT] at *
        unfold rOf
        omega

/-- An explicit bound on the budget. -/
theorem rOf_le (n w : ℕ) (hw : 1 ≤ w) :
    (rOf n w : ℝ) ≤ 2 * ((w : ℝ) + (w : ℝ) * Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ))) + 2 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hbase : (1 : ℝ) ≤ ((n : ℝ) + (w : ℝ)) / (w : ℝ) := by
    rw [le_div_iff₀ hw0]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hlog : 0 ≤ Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ)) := Real.log_nonneg hbase
  set T : ℝ := (w : ℝ) + (w : ℝ) * Real.log (((n : ℝ) + (w : ℝ)) / (w : ℝ)) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hlog2 : (0.6 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h1 : (⌈T / Real.log 2⌉₊ : ℝ) ≤ T / Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : T / Real.log 2 ≤ 2 * T := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold rOf
  push_cast
  linarith

/-! ### The scale of a set of address bits -/

/-- The scale of a set of `card` address bits: the finest scale `i < J` whose
window still contains `card`. -/
def iSc (lam : ℝ) (b J card : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (card : ℝ) * Lsc lam b i ≤ 2 ^ b) (J - 1)

theorem iSc_lt (lam : ℝ) (b J card : ℕ) (hJ : 1 ≤ J) : iSc lam b J card < J := by
  have := Nat.findGreatest_le (P := fun i => (card : ℝ) * Lsc lam b i ≤ 2 ^ b) (J - 1)
  unfold iSc
  omega

/-- The set is inside the coarse end of the window of its scale. -/
theorem iSc_le (lam : ℝ) (b J card : ℕ)
    (h0 : (card : ℝ) * Lsc lam b 0 ≤ 2 ^ b) :
    (card : ℝ) * Lsc lam b (iSc lam b J card) ≤ 2 ^ b := by
  unfold iSc
  exact Nat.findGreatest_spec (P := fun i => (card : ℝ) * Lsc lam b i ≤ 2 ^ b)
    (m := 0) (Nat.zero_le _) h0

/-- The next scale is too coarse. -/
theorem iSc_next (lam : ℝ) (b J card : ℕ) (h : iSc lam b J card + 1 < J) :
    (2 : ℝ) ^ b < (card : ℝ) * Lsc lam b (iSc lam b J card + 1) := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : iSc lam b J card + 1 ≤ J - 1 := by omega
  have := Nat.le_findGreatest (P := fun i => (card : ℝ) * Lsc lam b i ≤ 2 ^ b) h1 hcon
  unfold iSc at this
  omega

/-! ### Sums over tables -/

open Thm6B (wt)

/-- `∑_X z^(weight of X) = (1 + z)^(number of coordinates)`. -/
theorem sum_pow_wt {α : Type} [Fintype α] [DecidableEq α] (z : ℝ) :
    ∑ X : α → Bool, z ^ wt X = (1 + z) ^ Fintype.card α := by
  classical
  have hprod : ∀ X : α → Bool, z ^ wt X = ∏ a : α, (if X a then z else 1) := by
    intro X
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  calc ∑ X : α → Bool, z ^ wt X = ∑ X : α → Bool, ∏ a : α, (if X a then z else 1) := by
        exact Finset.sum_congr rfl fun X _ => hprod X
    _ = ∏ a : α, ∑ t : Bool, (if t then z else 1) :=
        (Fintype.prod_sum (fun (_ : α) (t : Bool) => if t then z else 1)).symm
    _ = (1 + z) ^ Fintype.card α := by
        simp [Finset.prod_const, add_comm]

/-- The tail of the sum, weighted geometrically. -/
theorem sum_pow_wt_tail {α : Type} [Fintype α] [DecidableEq α] (z : ℝ) (t₁ : ℕ)
    (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ∑ X ∈ univ.filter fun X : α → Bool => t₁ < wt X, z ^ wt X ≤
      Real.sqrt z ^ t₁ * (1 + Real.sqrt z) ^ Fintype.card α := by
  classical
  set w : ℝ := Real.sqrt z with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr hz0
  have hw2 : w ^ 2 = z := Real.sq_sqrt hz0.le
  have hwle : w ≤ 1 := by
    rw [hw, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hz1
  have hterm : ∀ X ∈ univ.filter fun X : α → Bool => t₁ < wt X, z ^ wt X ≤ w ^ t₁ * w ^ wt X := by
    intro X hX
    have hX' : t₁ < wt X := (mem_filter.mp hX).2
    have h1 : z ^ wt X = w ^ wt X * w ^ wt X := by
      rw [← pow_add, ← two_mul, pow_mul, hw2]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw0.le hwle hX'.le) (by positivity)
  calc ∑ X ∈ univ.filter fun X : α → Bool => t₁ < wt X, z ^ wt X
      ≤ ∑ X ∈ univ.filter fun X : α → Bool => t₁ < wt X, w ^ t₁ * w ^ wt X :=
        Finset.sum_le_sum hterm
    _ = w ^ t₁ * ∑ X ∈ univ.filter fun X : α → Bool => t₁ < wt X, w ^ wt X := by
        rw [Finset.mul_sum]
    _ ≤ w ^ t₁ * ∑ X : α → Bool, w ^ wt X := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun X _ _ => by positivity) (by positivity)
    _ = w ^ t₁ * (1 + w) ^ Fintype.card α := by rw [sum_pow_wt]

end Thm12

end

end SelectiveLookup
