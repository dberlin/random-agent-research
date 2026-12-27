module

public import FormulaComposition.RootPhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Finset Real

theorem prob_eq_count {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  unfold prob expUnif
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

namespace Periodic

open scoped ComplexConjugate

variable {k : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

private theorem gap {x : ℝ} (hx : 256 ≤ x) :
    exp (-x / 256) / 2 ≤ exp (-x / 512) ^ 2 - exp (-x / 128) := by
  have hh : 2 * exp (-x / 128) ≤ exp (-x / 256) := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp (x / 256) by
      linarith [add_one_le_exp (x / 256)]) (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]; linarith
  rw [← exp_nat_mul]; push_cast
  rw [show 2 * (-x / 512) = -x / 256 by ring]; linarith

/-- Root-of-unity tail via the XOR difference envelope. The exceptional
partners in each row are a translate of one common small set. -/
theorem phase_tail {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hk : 256 ≤ κ * k)
    (hN : 16 ≤ Fintype.card X) {z a : ℂ} (hz : ‖z‖ = 1) (hs : z.re ≤ 1 - 2 * κ)
    (ha : ‖a‖ ≤ 1) (g : (Fin k → X) → ℝ) (hg : ∀ x, |g x| = 1) :
    prob (fun R : Tables k X => exp (-(κ * k) / 512) ≤
      |overlap g (fun x => (a * wave z R x).re)|) ≤
      exp (-(k : ℝ) * Fintype.card X / 32) := by
  classical
  let x := κ * k
  let N := (Fintype.card X : ℝ)
  let M := (Fintype.card (Tables k X) : ℝ)
  let δ := exp (-x / 128)
  let t := exp (-x / 512)
  let B := exp (-(k : ℝ) * N / 16) * M
  let f (R : Tables k X) (y : Fin k → X) := a * wave z R y
  let v (R : Tables k X) := lift (f R)
  let χ (p : (Fin k → X) × Bool) := g p.1
  let bad (R : Tables k X) := univ.filter fun S => exp (-(k : ℝ) / 32) < envelope (difference R S)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hbad (R : Tables k X) : ((bad R).card : ℝ) ≤ B := by
    have hi : Function.Involutive (difference R) := by
      intro S; funext j y; unfold difference; cases R j y <;> cases S j y <;> rfl
    let e : Equiv.Perm (Tables k X) := ⟨_, _, hi, hi⟩
    have h := envelope_tail (k := k) hN
    unfold B bad
    rw [← div_le_iff₀ hM, ← prob_eq_count]
    refine le_trans (le_of_eq ?_) h
    unfold prob expUnif
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hpair (R S : Tables k X) : |overlap (v R) (v S)| ≤
      ‖cmean (fun y => wave z R y * conj (wave z S y))‖ := by
    unfold v
    rw [lift_overlap]
    refine (Complex.abs_re_le_norm _).trans ?_
    have he (y) : f R y * conj (f S y) = (a * conj a) * (wave z R y * conj (wave z S y)) := by
      unfold f; rw [map_mul]; ring
    simp_rw [he]
    rw [cmean_mul, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) ha).trans ha)
  have hu (R S : Tables k X) : |overlap (v R) (v S)| ≤ 1 := by
    refine (hpair R S).trans (cmean_norm _ fun y => ?_)
    simp [wave_unit hz]
  have hp : 0 < t ^ 2 - δ := lt_of_lt_of_le (by positivity) (gap hk)
  have hj := johnson_exceptions v χ (fun p => hg p.1) (show 0 ≤ t by unfold t; positivity)
    (show 0 ≤ δ by unfold δ; positivity) (sub_pos.mp hp) (show 0 ≤ B by unfold B; positivity)
    bad hbad (fun R S h => (hpair R S).trans (wave_pair hz hs hκ R S
      (le_of_not_gt fun hh => h (mem_filter.mpr ⟨mem_univ _, hh⟩)))) hu
  have he (R : Tables k X) : overlap g (fun y => (a * wave z R y).re) = overlap χ (v R) :=
    (lift_real (f R) g).symm
  simp_rw [he]
  rw [prob_eq_count, div_le_iff₀ hM]
  refine hj.trans ?_
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap hk) (by positivity))
  have hx : κ * k ≤ (k : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hκ'
  have hN' : (16 : ℝ) ≤ N := by unfold N; exact_mod_cast hN
  have hlarge : 2 * exp (-(k : ℝ) * N / 16) ≤ exp (-(k : ℝ) * N / 32) * exp (-(κ * k) / 256) := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp (1 : ℝ)])
      (exp_pos _).le) ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith
  change B ≤ exp (-(k : ℝ) * N / 32) * M * (exp (-(κ * k) / 256) / 2)
  unfold B
  linarith [mul_le_mul_of_nonneg_right hlarge hM.le]

end Periodic

end FormulaComposition
