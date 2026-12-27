module

public import GaussianGrid

@[expose] public section

namespace ThresholdCounting.Normal
open Finset

/-- A positive rational approximation, with no alternating cancellation.
Increasing the parameter by a factor of two halves the uniform error bound. -/
def approx (k : ℕ) (x : ℚ) : ℚ := (1 + x^2 / 2 / (2*k))⁻¹ ^ (2*k)

lemma approx_pos (k : ℕ) (x : ℚ) : 0 < approx k x := by unfold approx; positivity

lemma approx_le (k : ℕ) (x : ℚ) : approx k x ≤ 1 := by
  unfold approx
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp; positivity))

private lemma step {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (1+u)⁻¹ ∧ (1+u)⁻¹ - Real.exp (-u) ≤ u^2 * (1+u)⁻¹ := by
  constructor
  · rw [Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp u])
  · have h : (1+u)⁻¹ - (1-u) = u^2 * (1+u)⁻¹ := by field_simp; ring
    linarith [Real.add_one_le_exp (-u)]

private lemma powers {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : b-a ≤ c*b) (n : ℕ) :
    b^n - a^n ≤ n*c*b^n := by
  have hb := ha.trans hab
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (b^n-a^n)*a + (b-a)*b^n := by ring
      _ ≤ (b^n-a^n)*b + (b-a)*b^n := by
        gcongr; exact sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)
      _ ≤ (n*c*b^n)*b + c*b*b^n := add_le_add (mul_le_mul_of_nonneg_right ih hb)
        (mul_le_mul_of_nonneg_right h (pow_nonneg hb _))
      _ = _ := by push_cast; ring

/-- The bound is uniform even when the argument is far outside the grid.
Split the denominator power in half and use Bernoulli on each half. -/
theorem approx_error {k : ℕ} (hk : 0 < k) (x : ℚ) :
    |(approx k x : ℝ) - Real.exp (-((x : ℝ)^2)/2)| ≤ 2 / (k : ℝ) := by
  let u := (x : ℝ)^2 / 2 / (2*k)
  have hu : 0 ≤ u := by unfold u; positivity
  have hn : -((x : ℝ)^2)/2 = ((2*k : ℕ) : ℝ) * (-u) := by
    unfold u; push_cast; field_simp
  have e : (approx k x : ℝ) = (1+u)⁻¹ ^ (2*k) := by
    unfold approx u; push_cast; rfl
  obtain ⟨h,h'⟩ := step hu
  rw [e,hn,Real.exp_nat_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos _).le h _))]
  refine (powers (Real.exp_pos _).le h h' (2*k)).trans ?_
  have a : (k : ℝ) * u ≤ (1+u)^k := by
    linarith [one_add_mul_le_pow (show -2 ≤ u by linarith) k]
  have b : ((k : ℝ)*u)^2 ≤ (1+u)^(2*k) := by
    rw [mul_comm 2 k,pow_mul]; gcongr
  rw [inv_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast; nlinarith

/-- An integer radius gives a common mesh and weight precision without
computing logarithms, factorials or the Gaussian normalization constant. -/
def cells (A : ℕ) := 16 * A^3

def midpoint (A : ℕ) (j : Fin (cells A)) : ℚ :=
  -(A : ℚ) + (2 * (j.val : ℚ) + 1) * A / cells A

def rawWeight (A : ℕ) (j : Fin (cells A)) := approx (16 * A^2) (midpoint A j)

def grid {A : ℕ} (hA : 0 < A) : Grid (cells A) :=
  let z := ∑ j, rawWeight A j
  have hz : 0 < z := sum_pos (fun j _ => approx_pos _ _) ⟨⟨0,by unfold cells; positivity⟩,mem_univ _⟩
  ⟨midpoint A,fun j => rawWeight A j / z,fun j => div_nonneg (approx_pos _ _).le hz.le,
    by rw [← sum_div]; exact div_self hz.ne'⟩

theorem rawWeight_error {A : ℕ} (hA : 0 < A) (j : Fin (cells A)) :
    |(rawWeight A j : ℝ) - Real.exp (-((midpoint A j : ℝ)^2)/2)| ≤ 1 / (8 * (A : ℝ)^2) := by
  refine (approx_error (by positivity : 0 < 16 * A^2) _).trans_eq ?_
  push_cast; ring

end ThresholdCounting.Normal
