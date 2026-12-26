module

public import PathMaximum

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

variable {I A : Type*} [Fintype I] [Fintype A]

/-- One independent fair sign per address gives one hyperbolic cosine per address. -/
theorem expect_exp_rowForm (v : A → ℝ) :
    (𝔼 g, Real.exp (rowForm v g)) = ∏ a, Real.cosh (v a) := by
  rw [← tableMean_eq_expect, tableMean]
  simp only [rowForm, Real.exp_sum]
  rw [← Fintype.prod_sum (fun a b => Real.exp (v a * tableSign b))]
  have bit (x : ℝ) : (∑ b, Real.exp (x * tableSign b)) = Real.exp x + Real.exp (-x) := by
    rw [Fintype.sum_bool]
    simp [tableSign, add_comm]
  simp only [bit, Real.cosh_eq, prod_div_distrib, prod_const, card_univ]

/-- Resolve each absolute value with a row sign. For a fixed choice of signs,
the shared table is averaged only after the rows have been collected by address. -/
theorem expect_exp_sum_abs_rowForm_le (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) :
    (𝔼 g, Real.exp (∑ i, |rowForm (w i) g|)) ≤
      (2 : ℝ) ^ Fintype.card I * ∏ a, Real.cosh (∑ i, w i a) := by
  let v (s : I → Bool) (a : A) := ∑ i, tableSign (s i) * w i a
  have expand (s : I → Bool) (g : A → Bool) :
      rowForm (v s) g = ∑ i, tableSign (s i) * rowForm (w i) g := by
    simp only [rowForm, v, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have bound (s : I → Bool) (a : A) : |v s a| ≤ ∑ i, w i a := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i a)]
    cases h : s i <;> simp [tableSign]
  calc
    _ ≤ 𝔼 g, ∑ s : I → Bool, Real.exp (rowForm (v s) g) := by
      refine expect_le_expect fun g _ => ?_
      let s (i : I) := decide (rowForm (w i) g < 0)
      have hs : rowForm (v s) g = ∑ i, |rowForm (w i) g| := by
        rw [expand]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : rowForm (w i) g < 0
        · simp [s, tableSign, h, abs_of_neg h]
        · simp [s, tableSign, h, abs_of_nonneg (le_of_not_gt h)]
      rw [← hs]
      exact single_le_sum (f := fun r => Real.exp (rowForm (v r) g))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ s)
    _ = ∑ s : I → Bool, ∏ a, Real.cosh (v s a) := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun s _ => expect_exp_rowForm (v s)
    _ ≤ ∑ _s : I → Bool, ∏ a, Real.cosh (∑ i, w i a) := by
      refine sum_le_sum fun s _ => prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun a _ => ?_
      exact Real.cosh_le_cosh.mpr ((bound s a).trans (le_abs_self _))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]

private theorem abs_pow_le_tangent (x m : ℝ) (hm : 0 < m) (t : ℕ) :
    |x| ^ t ≤ m ^ t * Real.exp (-(t : ℝ)) * Real.exp ((t : ℝ) * |x| / m) := by
  have h : |x| / m ≤ Real.exp (|x| / m - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (|x| / m - 1)
  calc
    _ = m ^ t * (|x| / m) ^ t := by rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hm.ne']
    _ ≤ m ^ t * Real.exp (|x| / m - 1) ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h t) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Finite exponential-tangent upper estimate in Theorem 5. The rows need
not be normalized, and no parity condition on the moment is needed. -/
theorem expect_rowMoment_le_tangent (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) {t : ℕ} (ht : 0 < t) :
    (𝔼 g, ∏ i, |rowForm (p i) g| ^ t) ≤
      (∏ i, m i ^ t) * (2 : ℝ) ^ Fintype.card I * Real.exp (-(t : ℝ) * Fintype.card I) *
        ∏ a, Real.cosh (∑ i, (t : ℝ) * p i a / m i) := by
  let w (i : I) (a : A) := (t : ℝ) * p i a / m i
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hw (i : I) (a : A) : 0 ≤ w i a := div_nonneg (mul_nonneg ht'.le (hp i a)) (hm i).le
  have scale (i : I) (g : A → Bool) : |rowForm (w i) g| = (t : ℝ) * |rowForm (p i) g| / m i := by
    simp only [rowForm, w, div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum]
    rw [abs_div, abs_mul, abs_of_pos ht', abs_of_pos (hm i)]
  let C := (∏ i, m i ^ t) * Real.exp (-(t : ℝ) * Fintype.card I)
  have hC : 0 ≤ C := mul_nonneg (prod_nonneg fun i _ => pow_nonneg (hm i).le t) (Real.exp_pos _).le
  calc
    _ ≤ 𝔼 g, C * Real.exp (∑ i, |rowForm (w i) g|) := by
      refine expect_le_expect fun g _ => ?_
      calc
        _ ≤ ∏ i, m i ^ t * Real.exp (-(t : ℝ)) * Real.exp |rowForm (w i) g| := by
          refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          rw [scale]
          exact abs_pow_le_tangent _ _ (hm i) t
        _ = _ := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul,
            mul_comm (Fintype.card I : ℝ), Real.exp_sum]
    _ ≤ C * ((2 : ℝ) ^ Fintype.card I * ∏ a, Real.cosh (∑ i, w i a)) := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (expect_exp_sum_abs_rowForm_le w hw) hC
    _ = _ := by unfold C w; ring

end SelectiveLookup
