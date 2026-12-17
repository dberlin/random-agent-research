module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GrowingBudget
noncomputable section
open Finset
open scoped ComplexConjugate

/-- The additive phase with period one used in the moment expansion. -/
def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_mul (k : ℕ) (x : ℝ) : phase (k*x) = phase x ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem phase_nat (n : ℕ) : phase n = 1 := by simpa using phase_int n

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  change phase (-x) = conj (phase x)
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * star (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

/-- A single free digit contributes an absolute cosine. -/
theorem phase_digit (x : ℝ) : ‖1 + phase x‖ = 2 * |Real.cos (Real.pi*x)| := by
  have eq : 1 + phase x = (2 * (Real.cos (Real.pi*x) : ℂ)) * phase (x/2) := by
    have he : phase (x/2) + phase (-(x/2)) = 2 * (Real.cos (Real.pi*x) : ℂ) := by
      rw [phase_neg]
      change phase (x/2) + conj (phase (x/2)) = _
      rw [Complex.add_conj, phase, Complex.exp_ofReal_mul_I_re]
      rw [show 2*Real.pi*(x/2) = Real.pi*x by ring]
      push_cast
      rfl
    rw [← he, add_mul, ← phase_add, ← phase_add, neg_add_cancel, phase_zero, add_comm,
      show x/2 + x/2 = x by ring]
  rw [eq, norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

end
end GrowingBudget
