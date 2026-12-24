module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MonoidRestrictions

private theorem log_double_cost {A B Q t : ℕ} (hA : 0 < A) (hQ : 0 < Q) (ht : 0 < t) :
    Real.log (2 * ((A : ℝ) * t ^ 2 * Q ^ t) ^ (B * t)) ≤
      (2 + (B : ℝ) * (A + 2 + (Q : ℝ))) * (t : ℝ) ^ 2 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have bound (x : ℝ) (hx : 0 < x) : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  calc
    _ ≤ 2 * (t : ℝ) ^ 2 + B * (t : ℝ) *
        ((A : ℝ) * t + 2 * t + (t : ℝ) * Q) := by
      apply add_le_add
      · exact (bound 2 (by norm_num)).trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ht1))
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (add_le_add ((bound A (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) ht1))
          (mul_le_mul_of_nonneg_left (bound t (by positivity)) (by norm_num)))
          (mul_le_mul_of_nonneg_left (bound Q (by positivity)) (by positivity))
    _ = _ := by ring

/-- Choose the integer scale just below the square-root logarithmic cutoff,
so the additive cost is at most half the input length. -/
theorem growth_cost (A B Q : ℕ) (hA : 0 < A) (_hB : 0 < B) (hQ : 0 < Q) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : ℕ,
      (∀ t : ℕ, 0 < t → n ≤ w / (t + 1) + (A * t ^ 2 * Q ^ t) ^ (B * t)) →
      c * n * Real.sqrt (Real.log n) ≤ (w : ℝ) := by
  let D : ℝ := 2 + (B : ℝ) * (A + 2 + (Q : ℝ))
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.exp D)
  refine ⟨1 / (2 * Real.sqrt D), by positivity, n₀, ?_⟩
  intro n hn w hw
  have hexp := hn₀.trans_le (Nat.cast_le.mpr hn)
  have hn' := (Real.exp_pos D).trans hexp
  have hlog : D ≤ Real.log n := (Real.le_log_iff_exp_le hn').mpr hexp.le
  let x := Real.sqrt (Real.log n / D)
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hD).mpr hlog)
  let t := ⌊x⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr hx
  have hsq : D * (t : ℝ) ^ 2 ≤ Real.log n := by
    rw [mul_comm, ← le_div_iff₀ hD]
    exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ x by unfold x; positivity)) 2).trans_eq
      (Real.sq_sqrt (div_nonneg (hD.le.trans hlog) hD.le))
  have hcost : 2 * (A * t ^ 2 * Q ^ t) ^ (B * t) ≤ n := by
    have h := (log_double_cost (B := B) hA hQ ht).trans hsq
    exact_mod_cast (Real.log_le_log_iff (by positivity) hn').mp h
  have hdiv := hw t ht
  have hwidth : n * (t + 1) ≤ 2 * w := calc
    _ ≤ 2 * (w / (t + 1)) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hreal : (n : ℝ) * ((t : ℝ) + 1) ≤ 2 * w := by exact_mod_cast hwidth
  calc
    _ = (n : ℝ) * x / 2 := by
      unfold x
      rw [Real.sqrt_div (hD.le.trans hlog)]
      ring
    _ ≤ (n : ℝ) * ((t : ℝ) + 1) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le
        (by positivity)) (by norm_num)
    _ ≤ _ := by linarith

end MonoidRestrictions

#check MonoidRestrictions.growth_cost
#print axioms MonoidRestrictions.growth_cost
