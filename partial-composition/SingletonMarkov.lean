module
public import UpperComposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

@[expose] public section
namespace PartialComposition
open Finset Polynomial Interpolate
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {d : ℕ} {F : Cube I → ℝ}

namespace Interpolate

/-- Flip coordinate `i` at the all-true vertex. -/
def singleFlip (i : I) : Cube I := fun j => if j = i then false else true

private theorem char_drop (a : ℝ) (s : Finset I) :
    2 * (derivative (C a * X ^ s.card)).eval 1 =
      ∑ i, (a * χ s (fun _ => true) - a * χ s (singleFlip i)) := by
  have top : χ s (fun _ => true) = 1 := by simp [χ, bit, sgn]
  have flip (i : I) : χ s (singleFlip i) = if i ∈ s then -1 else 1 := by
    have e (j : I) : bit j (singleFlip i) = if j = i then -1 else 1 := by
      by_cases h : j = i <;> simp [singleFlip, bit, sgn, h]
    simp only [χ, e, prod_ite_eq']
  calc
    _ = ∑ i : I, if i ∈ s then 2 * a else 0 := by
      simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        mul_one, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [top, flip]
      split <;> ring

/-- Carry an extra character through degree induction so a repeated coordinate cancels. -/
private def HasDiagonal (d : ℕ) (F : Cube I → ℝ) : Prop :=
    ∀ s : Finset I, ∃ P : ℝ[X], P.degree ≤ ↑(d + s.card) ∧
      (∀ t, P.eval t = value (fun z => F z * χ s z) (fun _ => t)) ∧
      2 * (derivative P).eval 1 = ∑ i, (F (fun _ => true) * χ s (fun _ => true) -
        F (singleFlip i) * χ s (singleFlip i))

private theorem diagonal_aux (h : Deg (ordinary I).coord d F) : HasDiagonal d F := by
  apply h.by_var HasDiagonal
  · intro a s
    refine ⟨C a * X ^ s.card, by simpa only [zero_add] using degree_C_mul_X_pow_le s.card a,
      fun t => ?_, char_drop a s⟩
    have e := char_value s (fun _ => t)
    rw [prod_const] at e
    rw [eval_mul, eval_C, eval_pow, eval_X, ← e]
    unfold value
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  · intro c f g hf hg s
    obtain ⟨P, dp, ep, hp⟩ := hf s
    obtain ⟨Q, dq, eq, hq⟩ := hg s
    refine ⟨P + Q, degree_add_le_of_degree_le dp dq, fun t => ?_, ?_⟩
    · simp only [eval_add, ep, eq, value, add_mul, mul_add, sum_add_distrib]
    · rw [map_add, eval_add, mul_add, hp, hq, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
  · intro c f hf i s
    obtain ⟨t, ht, et⟩ := Interpolate.append s i
    obtain ⟨P, dp, ep, hp⟩ := hf t
    have e (z : Cube I) : f z * (ordinary I).coord i z * χ s z = f z * χ t z := by
      change f z * bit i z * χ s z = _
      rw [← et]
      ring
    refine ⟨P, dp.trans (Nat.cast_le.mpr (by omega)), ?_, ?_⟩
    · simpa only [e] using ep
    · simpa only [e] using hp
  · intro a b f hf hab s
    obtain ⟨P, dp, hp⟩ := hf s
    exact ⟨P, dp.trans (Nat.cast_le.mpr (Nat.add_le_add_right hab _)), hp⟩

/-- The diagonal of the multilinear extension, including its endpoint derivative. -/
theorem diagonal (h : Deg (ordinary I).coord d F) :
    ∃ P : ℝ[X], P.degree ≤ d ∧ (∀ t, P.eval t = value F (fun _ => t)) ∧
      2 * (derivative P).eval 1 = ∑ i, (F (fun _ => true) - F (singleFlip i)) := by
  simpa [χ] using diagonal_aux h ∅

end Interpolate

/-- Markov's endpoint inequality bounds the sum of signed drops, even if `F` does
not attain its maximum at the all-true vertex. -/
theorem singleton_drop_sum_le (h : Deg (ordinary I).coord d F) (b : ∀ z, |F z| ≤ 1) :
    ∑ i, (F (fun _ => true) - F (singleFlip i)) ≤ 2 * (d : ℝ) ^ 2 := by
  obtain ⟨P, dp, ep, drops⟩ := diagonal h
  have bound (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |P.eval t| ≤ 1 := by
    rw [ep]
    exact Interpolate.bounded (fun _ => abs_le.mpr ht) b
  rw [← drops]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast] using
    Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl dp bound

/-- A drop of at least `2/3` in every singleton experiment bounds the cube dimension. -/
theorem singleton_markov (h : Deg (ordinary I).coord d F) (b : ∀ z, |F z| ≤ 1)
    (drop : ∀ i, 2 / 3 ≤ F (fun _ => true) - F (singleFlip i)) :
    Fintype.card I ≤ 3 * d ^ 2 := by
  have lo := (sum_le_sum (s := univ) (fun i _ => drop i)).trans (singleton_drop_sum_le h b)
  rw [sum_const, card_univ, nsmul_eq_mul] at lo
  have hi : (Fintype.card I : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by linarith
  exact_mod_cast hi

#check singleton_drop_sum_le
#print axioms singleton_drop_sum_le
#check singleton_markov
#print axioms singleton_markov

end
end PartialComposition
