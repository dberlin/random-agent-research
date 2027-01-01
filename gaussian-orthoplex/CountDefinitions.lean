module

public import PressureBenchmark

@[expose] public section
open ProbabilityTheory MeasureTheory Set

namespace GaussianOrthoplex.Count

noncomputable section

def z (d m : ℕ) : ℝ := (m : ℝ) / (2 * d) - 1

def q (t : ℝ) : ℝ := (gaussianReal 0 1).real (Icc (-t) t)

def p (t : ℝ) : ℝ := 2 * t * gaussianPDFReal 0 1 t / q t

def w (t : ℝ) : ℝ := p t * (1 - p t)

def b (u t : ℝ) : ℝ := (Real.sqrt (1 + 4 * u * w t) - 1) / 2

def J (u t : ℝ) : ℝ := ∫ s in Ioi t, b u s / s

def C : ℝ := (∫ s in Ioi (0 : ℝ), w s / s) / 2

def benchmark (d m : ℕ) (t : ℝ) : ℝ := q t ^ d * Real.exp (-(d : ℝ) * J (z d m) t)

def volumeBenchmark (d m : ℕ) : ℝ := (2 : ℝ) ^ d * Real.exp (-(d : ℝ) * J (z d m) 0)

theorem z_gt_neg_one {d m : ℕ} [NeZero d] [NeZero m] : -1 < z d m := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  unfold z
  linarith only [div_pos hm (mul_pos zero_lt_two hd)]

theorem z_ne_zero {d m : ℕ} [NeZero d] (h : m ≠ 2 * d) : z d m ≠ 0 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  intro he
  have h' := (div_eq_one_iff_eq (mul_pos zero_lt_two hd).ne').mp (sub_eq_zero.mp he)
  apply h
  exact_mod_cast h'

theorem volumeBenchmark_pos (d m : ℕ) : 0 < volumeBenchmark d m :=
  mul_pos (pow_pos zero_lt_two d) (Real.exp_pos _)

end

end GaussianOrthoplex.Count
