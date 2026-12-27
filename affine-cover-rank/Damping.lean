import Mathlib

/-!
# The Chebyshev damping polynomial (Theorems 12 and 13)

For `0 < β ≤ 1/2` and a degree `k`, `damp β k` is the normalized Chebyshev residual
`T_k((1+β-2x)/(1-β)) / T_k((1+β)/(1-β))` and `dampQ β k` is the polynomial `Q` with
`1 - x Q(x) = damp β k (x)`.

* `csum p`: the absolute coefficient sum `∑ |p_i|`, a submultiplicative norm (`csum_add_le`,
  `csum_mul_le`), with `|p(x)| ≤ csum p` for `|x| ≤ 1`.
* `damp_eval_zero`: the residual equals one at zero.
* `csum_damp_le`, `csum_dampQ_le`: both coefficient sums are at most `15^k`.
* `abs_damp_le`: `|damp β k (x)| ≤ 2 exp(-2k√β)` on `[β,1]`.
* `damp_identity`, `damp_identity_eval`: `1 - x Q(x) = damp β k (x)`.

This file is self-contained (it imports only Mathlib).
-/

namespace AffineCoverRank.Damping
open Polynomial Finset Real
noncomputable section

/-- Absolute coefficient sum of a real polynomial. -/
def csum (p : ℝ[X]) : ℝ := ∑ i ∈ p.support, |p.coeff i|

lemma csum_eq_of_subset (p : ℝ[X]) {s : Finset ℕ} (h : p.support ⊆ s) :
    csum p = ∑ i ∈ s, |p.coeff i| :=
  sum_subset h fun i _ hi => by simp [notMem_support_iff.mp hi]

lemma csum_nonneg (p : ℝ[X]) : 0 ≤ csum p := sum_nonneg fun _ _ => abs_nonneg _

lemma csum_add_le (p q : ℝ[X]) : csum (p + q) ≤ csum p + csum q := by
  classical
  rw [csum_eq_of_subset (p + q) support_add, csum_eq_of_subset p subset_union_left,
    csum_eq_of_subset q subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma csum_zero : csum 0 = 0 := by simp [csum]

lemma csum_sum_le {α : Type*} (s : Finset α) (F : α → ℝ[X]) :
    csum (∑ a ∈ s, F a) ≤ ∑ a ∈ s, csum (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [csum_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (csum_add_le _ _).trans (by linarith)

lemma csum_monomial (n : ℕ) (a : ℝ) : csum (monomial n a) = |a| := by
  by_cases ha : a = 0
  · simp [ha, csum_zero]
  · simp [csum, support_monomial n ha]

lemma csum_mul_le (p q : ℝ[X]) : csum (p * q) ≤ csum p * csum q := by
  rw [mul_eq_sum_sum]
  refine (csum_sum_le _ _).trans ?_
  unfold csum
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def, mul_sum]
  refine (csum_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [csum_monomial, abs_mul]

lemma csum_C (a : ℝ) : csum (C a) = |a| := by
  rw [← monomial_zero_left, csum_monomial]

lemma csum_one : csum 1 = 1 := by
  rw [← C_1, csum_C, abs_one]

lemma csum_X : csum X = 1 := by
  rw [← monomial_one_one_eq_X, csum_monomial, abs_one]

lemma csum_neg (p : ℝ[X]) : csum (-p) = csum p := by
  simp [csum]

lemma csum_sub_le (p q : ℝ[X]) : csum (p - q) ≤ csum p + csum q := by
  rw [sub_eq_add_neg]
  exact (csum_add_le _ _).trans_eq (by rw [csum_neg])

lemma csum_C_mul_le (a : ℝ) (p : ℝ[X]) : csum (C a * p) ≤ |a| * csum p :=
  (csum_mul_le _ _).trans_eq (by rw [csum_C])

lemma csum_pow_le (p : ℝ[X]) (k : ℕ) : csum (p ^ k) ≤ csum p ^ k := by
  induction k with
  | zero => simp [csum_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (csum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (csum_nonneg _))

/-- On the unit interval a polynomial is bounded by its coefficient sum. -/
lemma abs_eval_le_csum (p : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) : |p.eval x| ≤ csum p := by
  rw [eval_eq_sum, Polynomial.sum_def]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

lemma csum_divX_le (p : ℝ[X]) : csum (divX p) ≤ csum p := by
  classical
  unfold csum
  have h : ∑ i ∈ (divX p).support, |(divX p).coeff i| =
      ∑ k ∈ (divX p).support.image (· + 1), |p.coeff k| := by
    rw [sum_image fun a _ b _ h => Nat.succ_injective h]
    exact sum_congr rfl fun i _ => by rw [coeff_divX]
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  rw [mem_support_iff, coeff_divX] at hi
  exact mem_support_iff.mpr hi

/-- The affine argument `(1+β-2x)/(1-β)`. -/
def arg (β : ℝ) : ℝ[X] := C ((1 + β) / (1 - β)) - C (2 / (1 - β)) * X

/-- The unnormalized numerator `T_k((1+β-2x)/(1-β))`. -/
def num (β : ℝ) (k : ℕ) : ℝ[X] := (Chebyshev.T ℝ (k : ℤ)).comp (arg β)

/-- The normalized Chebyshev residual. -/
def damp (β : ℝ) (k : ℕ) : ℝ[X] := C (1 / (num β k).eval 0) * num β k

/-- The quotient `Q` with `1 - x Q(x) = damp β k (x)`. -/
def dampQ (β : ℝ) (k : ℕ) : ℝ[X] := -divX (damp β k)

lemma csum_arg_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) : csum (arg β) ≤ 7 := by
  unfold arg
  refine (csum_sub_le _ _).trans ?_
  have hx := csum_C_mul_le (2 / (1 - β)) X
  rw [csum_X, mul_one] at hx
  rw [csum_C]
  have hb : 0 < 1 - β := by linarith
  rw [abs_of_pos (by positivity)] at hx ⊢
  have e : (1 + β) / (1 - β) + 2 / (1 - β) ≤ 7 := by
    rw [← add_div, div_le_iff₀ hb]; linarith
  linarith

lemma num_zero (β : ℝ) : num β 0 = 1 := by simp [num]

lemma num_one (β : ℝ) : num β 1 = arg β := by simp [num]

lemma num_add_two (β : ℝ) (k : ℕ) :
    num β (k + 2) = C 2 * arg β * num β (k + 1) - num β k := by
  unfold num
  push_cast
  rw [Chebyshev.T_add_two]
  simp only [mul_comp, sub_comp, X_comp]
  rw [show ((2 : ℝ[X]).comp (arg β)) = C 2 from by
    rw [← map_ofNat C 2, C_comp]]

lemma csum_num_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    csum (num β k) ≤ 15 ^ k ∧ csum (num β (k + 1)) ≤ 15 ^ (k + 1) := by
  have ha := csum_arg_le h0 h1
  induction k with
  | zero =>
    rw [num_zero, num_one, csum_one]
    constructor <;> norm_num
    linarith
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [num_add_two]
    refine (csum_sub_le _ _).trans ?_
    have h2 : csum (C 2 * arg β * num β (k + 1)) ≤ 2 * 7 * 15 ^ (k + 1) := by
      refine (csum_mul_le _ _).trans (mul_le_mul ?_ ih.2 (csum_nonneg _) (by norm_num))
      refine (csum_C_mul_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h3 := ih.1
    have e : (15 : ℝ) ^ (k + 1 + 1) = 15 * 15 ^ (k + 1) := by ring
    have e' : (15 : ℝ) ^ (k + 1) = 15 * 15 ^ k := by ring
    have hp : (0 : ℝ) < 15 ^ k := by positivity
    rw [e]
    nlinarith

lemma num_eval (β : ℝ) (k : ℕ) (x : ℝ) :
    (num β k).eval x = (Chebyshev.T ℝ (k : ℤ)).eval ((1 + β) / (1 - β) - 2 / (1 - β) * x) := by
  simp [num, arg, eval_comp]

/-- `exp(2s) ≤ (1+s)/(1-s)` in logarithmic form. -/
lemma two_mul_le_log {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  rw [Real.log_div (by linarith) (by linarith)]
  have h := hasSum_log_sub_log_of_abs_lt_one (x := s) (by rwa [abs_of_nonneg h0])
  have hle := le_hasSum h 0 fun j _ => by positivity
  simpa using hle

lemma cosh_aux {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    (1 + s * s) / (1 - s * s) = ((1 + s) / (1 - s) + ((1 + s) / (1 - s))⁻¹) / 2 := by
  have a1 : 1 - s ≠ 0 := by linarith
  have a2 : 1 + s ≠ 0 := by linarith
  have a3 : 1 - s * s ≠ 0 := by nlinarith
  rw [inv_div, div_add_div _ _ a1 a2,
    div_div, div_eq_div_iff a3 (mul_ne_zero (mul_ne_zero a1 a2) two_ne_zero)]
  ring

lemma cosh_arg {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    (1 + β) / (1 - β) = Real.cosh (Real.log ((1 + √β) / (1 - √β))) := by
  have hs0 : 0 < √β := Real.sqrt_pos.mpr h0
  have hss : √β * √β = β := Real.mul_self_sqrt h0.le
  have hs1 : √β < 1 := by nlinarith
  rw [Real.cosh_log (div_pos (by linarith) (by linarith)), ← cosh_aux hs0.le hs1, hss]

/-- The denominator is exponentially large. -/
lemma num_eval_zero_ge {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    Real.exp (2 * k * √β) / 2 ≤ (num β k).eval 0 := by
  set s := √β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hss : s * s = β := Real.mul_self_sqrt h0.le
  have hs1 : s < 1 := by nlinarith
  have hy : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
  have hc : (1 + β) / (1 - β) = Real.cosh (Real.log ((1 + s) / (1 - s))) :=
    cosh_arg h0 h1
  rw [num_eval, mul_zero, sub_zero, hc, Chebyshev.T_real_cosh, Real.cosh_eq]
  have hl := two_mul_le_log hs0.le hs1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he : Real.exp (2 * k * s) ≤ Real.exp (((k : ℤ) : ℝ) * Real.log ((1 + s) / (1 - s))) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hp := Real.exp_pos (-(((k : ℤ) : ℝ) * Real.log ((1 + s) / (1 - s))))
  linarith

lemma one_le_num_eval_zero {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    1 ≤ (num β k).eval 0 := by
  have hc := cosh_arg h0 h1
  rw [num_eval, mul_zero, sub_zero, hc, Chebyshev.T_real_cosh]
  exact Real.one_le_cosh _

theorem damp_eval_zero {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    (damp β k).eval 0 = 1 := by
  have h := one_le_num_eval_zero h0 h1 k
  unfold damp
  rw [eval_mul, eval_C, one_div, inv_mul_cancel₀ (by linarith)]

theorem csum_damp_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    csum (damp β k) ≤ 15 ^ k := by
  have h := one_le_num_eval_zero h0 h1 k
  unfold damp
  refine (csum_C_mul_le _ _).trans ?_
  rw [abs_of_pos (one_div_pos.mpr (by linarith))]
  calc 1 / (num β k).eval 0 * csum (num β k) ≤ 1 * csum (num β k) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr h) (csum_nonneg _)
    _ ≤ 15 ^ k := by rw [one_mul]; exact (csum_num_le h0 h1 k).1

theorem csum_dampQ_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    csum (dampQ β k) ≤ 15 ^ k := by
  unfold dampQ
  rw [csum_neg]
  exact (csum_divX_le _).trans (csum_damp_le h0 h1 k)

/-- On `[β,1]` the residual is at most `2 exp(-2k√β)` in magnitude. -/
theorem abs_damp_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) {x : ℝ}
    (hx0 : β ≤ x) (hx1 : x ≤ 1) :
    |(damp β k).eval x| ≤ 2 * Real.exp (-(2 * k * √β)) := by
  have hd := num_eval_zero_ge h0 h1 k
  have hpos : 0 < Real.exp (2 * k * √β) / 2 := by positivity
  have hb : 0 < 1 - β := by linarith
  have hn : |(num β k).eval x| ≤ 1 := by
    rw [num_eval]
    apply Chebyshev.abs_eval_T_real_le_one
    have e : (1 + β) / (1 - β) - 2 / (1 - β) * x = (1 + β - 2 * x) / (1 - β) := by ring
    rw [e, abs_le, le_div_iff₀ hb, div_le_iff₀ hb]
    constructor <;> linarith
  unfold damp
  rw [eval_mul, eval_C, abs_mul, abs_of_pos (one_div_pos.mpr (by linarith)), Real.exp_neg]
  calc 1 / (num β k).eval 0 * |(num β k).eval x| ≤ 1 / (Real.exp (2 * k * √β) / 2) * 1 :=
        mul_le_mul (one_div_le_one_div_of_le hpos hd) hn (abs_nonneg _) (by positivity)
    _ = 2 * (Real.exp (2 * k * √β))⁻¹ := by field_simp

/-- `1 - x Q(x)` is the residual, as polynomials. -/
theorem damp_identity {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    1 - X * dampQ β k = damp β k := by
  have h := divX_mul_X_add (damp β k)
  have hc : (damp β k).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, damp_eval_zero h0 h1]
  rw [hc, C_1] at h
  unfold dampQ
  linear_combination h

theorem damp_identity_eval {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) (x : ℝ) :
    1 - x * (dampQ β k).eval x = (damp β k).eval x := by
  rw [← damp_identity h0 h1 k]
  simp

/-- The reusable existence statement, for every degree and every `β ∈ (0,1/2]`. -/
theorem exists_damping {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) (k : ℕ) :
    ∃ ρ Q : ℝ[X], ρ.eval 0 = 1 ∧ csum ρ ≤ 15 ^ k ∧ csum Q ≤ 15 ^ k ∧
      (∀ x, β ≤ x → x ≤ 1 → |ρ.eval x| ≤ 2 * Real.exp (-(2 * k * √β))) ∧
      (∀ x, 1 - x * Q.eval x = ρ.eval x) :=
  ⟨damp β k, dampQ β k, damp_eval_zero h0 h1 k, csum_damp_le h0 h1 k, csum_dampQ_le h0 h1 k,
    fun _ hx0 hx1 => abs_damp_le h0 h1 k hx0 hx1, damp_identity_eval h0 h1 k⟩

#print axioms exists_damping
#print axioms abs_eval_le_csum
#print axioms csum_mul_le
end
end AffineCoverRank.Damping
