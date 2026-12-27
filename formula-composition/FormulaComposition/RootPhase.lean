module

public import FormulaComposition.PhaseMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Periodic

open Finset Real ZMod
open scoped ComplexConjugate

variable {m k : ℕ} [NeZero m]

noncomputable def kappa (m : ℕ) := sin (π / (m : ℝ)) ^ 2

omit [NeZero m] in
theorem kappa_bounds (hm : 2 ≤ m) : 0 < kappa m ∧ kappa m ≤ 1 := by
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : (0 : ℝ) < m := by linarith
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < π / (m : ℝ) by positivity)
    ((div_lt_iff₀ h₀).mpr (by nlinarith [pi_pos]))
  exact ⟨pow_pos hp 2, by unfold kappa; nlinarith [Real.sin_le_one (π / m)]⟩

theorem unit_root (j : ZMod m) : ‖stdAddChar j‖ = 1 := by simp [stdAddChar_apply]

theorem separated_root (hm : 2 ≤ m) (j : ZMod m) (hj : j ≠ 0) :
    (stdAddChar j).re ≤ 1 - 2 * kappa m := by
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : (0 : ℝ) < m := by linarith
  have hj₀ : j.val ≠ 0 := by simpa using hj
  have hlow : (1 : ℝ) ≤ j.val := by exact_mod_cast Nat.pos_of_ne_zero hj₀
  have hhi : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.val_lt
  let t := π * ((j.val : ℝ) / m)
  have ht : π / m ≤ t := by
    unfold t; field_simp; exact hlow
  have ht' : π / m ≤ π - t := by
    unfold t; field_simp; nlinarith [pi_pos]
  have hsin : sin (π / m) ≤ sin t := by
    rcases le_total t (π / 2) with h | h
    · exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos, show 0 < π / (m : ℝ) by positivity],
        ht.trans h⟩ ⟨by linarith [pi_pos, show 0 < π / (m : ℝ) by positivity], h⟩ ht
    · rw [← sin_pi_sub t]
      exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos, show 0 < π / (m : ℝ) by positivity],
        by linarith⟩ ⟨by linarith [pi_pos, show 0 < π / (m : ℝ) by positivity], by linarith⟩ ht'
  have hs : 0 ≤ sin (π / (m : ℝ)) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    show 2 * π * ((j.val : ℝ) / m) = 2 * t by unfold t; ring, cos_two_mul]
  unfold kappa
  nlinarith [pow_le_pow_left₀ hs hsin 2, sin_sq_add_cos_sq t]

noncomputable def letter (z : ℂ) (b : Bool) : ℂ := if b then z else 1

theorem letter_unit {z : ℂ} (hz : ‖z‖ = 1) (b : Bool) : ‖letter z b‖ = 1 := by
  cases b <;> simp [letter, hz]

theorem letter_pair {z : ℂ} {κ : ℝ} (hz : ‖z‖ = 1) (hs : z.re ≤ 1 - 2 * κ)
    (a b c d : Bool) :
    ((letter z a * conj (letter z b)) * conj (letter z c * conj (letter z d))).re ≤
      1 + κ * (boolSign (xor a b) * boolSign (xor c d) + (-1)) := by
  by_cases h : xor a b = xor c d
  · rw [h, ← sq, ← sq_abs, abs_boolSign]
    have hn : ‖(letter z a * conj (letter z b)) * conj (letter z c * conj (letter z d))‖ = 1 := by
      simp only [norm_mul, Complex.norm_conj, letter_unit hz, one_mul]
    exact (Complex.re_le_norm _).trans (by rw [hn]; norm_num)
  have he : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have he' : conj z * z = 1 := by rw [mul_comm, he]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp at h <;> norm_num [letter, boolSign, he, he'] <;> linarith

variable {X : Type} [Fintype X] [Nonempty X]

noncomputable def wave (z : ℂ) (R : Tables k X) (x : Fin k → X) :=
  ∏ i, letter z (R i (x i))

omit [Fintype X] [Nonempty X] in
theorem wave_unit {z : ℂ} (hz : ‖z‖ = 1) (R : Tables k X) (x : Fin k → X) :
    ‖wave z R x‖ = 1 := by
  rw [wave, norm_prod]; exact prod_eq_one fun _ _ => letter_unit hz _

def difference (R S : Tables k X) : Tables k X := fun i x => xor (R i x) (S i x)

omit [Nonempty X] in
theorem envelope_log (R : Tables k X) (h : envelope R ≤ exp (-(k : ℝ) / 32)) :
    ∑ i, log (clipped (R i)) ≤ -(k : ℝ) / 32 := by
  have hp (i : Fin k) : 0 < clipped (R i) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_max_left _ _)
  rw [← log_prod (fun i _ => (hp i).ne'), log_le_iff_le_exp (prod_pos fun i _ => hp i)]
  exact h

theorem wave_pair {z : ℂ} {κ : ℝ} (hz : ‖z‖ = 1) (hs : z.re ≤ 1 - 2 * κ) (hκ : 0 ≤ κ)
    (R S : Tables k X) (h : envelope (difference R S) ≤ exp (-(k : ℝ) / 32)) :
    ‖cmean (fun x => wave z R x * conj (wave z S x))‖ ≤ exp (-(κ * k) / 128) := by
  let f (j : Fin k) (x : X) := letter z (R j x) * conj (letter z (S j x))
  have he (x : Fin k → X) : wave z R x * conj (wave z S x) = ∏ i, f i (x i) := by
    simp only [wave, map_prod, ← prod_mul_distrib, f]
  simp_rw [he]
  rw [cmean_pi f, norm_prod]
  have hb (i : Fin k) := separating_phase (f i) (difference R S i) hκ (fun _ _ =>
    letter_pair hz hs _ _ _ _)
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i)).trans ?_
  rw [← exp_sum, ← mul_sum, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (envelope_log _ h) hκ]

end FormulaComposition.Periodic
