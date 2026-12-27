module

public import FormulaComposition.GridLift
public import FormulaComposition.StencilBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset

variable {k m r t : ℕ}

noncomputable def raw (t m r : ℕ) (z : Bits k) := (Fintype.card (Bits k) : ℝ) *
  functional m r (lift t (fun y => if y = z then 1 else 0))

theorem raw_pairing (t m r : ℕ) (f : Bits k → ℝ) :
    overlap (raw t m r) f = functional m r (lift t f) := by
  let u (z : Bits k) := lift t (fun y => if y = z then 1 else 0)
  have he (x : ℝ) : lift t f x = ∑ z, f z * u z x := by
    unfold u lift average
    simp_rw [← expUnif_mul]
    rw [← mean_sum univ (fun z p => f z * (if slice ⌊(t : ℝ) + x⌋₊ p = z then 1 else 0))]
    simp [mul_ite]
  rw [funext he, functional_sum univ f u, overlap, expUnif, sum_div]
  apply sum_congr rfl
  intro z _
  have hp : (Fintype.card (Bits k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold raw u; field_simp

private theorem lift_le {f : Bits k → ℝ} (hf : ∀ z, |f z| ≤ 1) (t : ℕ) (x : ℝ) :
    |lift t f x| ≤ 1 := (abs_expUnif_le _).trans (expUnif_le_const fun _ => hf _)

theorem raw_norm (k t m r : ℕ) (hr : 1 ≤ r) :
    expUnif (fun z : Bits k => |raw t m r z|) ≤ 2 + 14 / r := by
  let f (z : Bits k) := if 0 ≤ raw t m r z then (1 : ℝ) else -1
  have he (z : Bits k) : |raw t m r z| = raw t m r z * f z := by
    unfold f; split
    · next h => rw [abs_of_nonneg h, mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
  have hf (z : Bits k) : |f z| ≤ 1 := by unfold f; split <;> norm_num
  simp_rw [he]
  rw [show expUnif (fun z => raw t m r z * f z) = _ from raw_pairing t m r f]
  have h := jump_approximation m r hr (lift_le hf t)
  linarith [(abs_le.mp h).2, (abs_le.mp (lift_le hf t 0)).2, (abs_le.mp (lift_le hf t (-1))).1]

/-- An arbitrary total outer function may be used, provided that it
changes sign between two consecutive full layers. -/
def Jump (H : Bits k → Bool) (t : ℕ) : Prop :=
  ∃ b : Bool, (∀ z, level z = t → H z = b) ∧ (∀ z, level z = t - 1 → H z = !b)

theorem raw_jump {H : Bits k → Bool} (h : Jump H t) (ht : 1 ≤ t) (hk : t ≤ k) (m r : ℕ)
    (hr : 1 ≤ r) : 2 - 14 / r ≤ |overlap (raw t m r) (fun z => boolSign (H z))| := by
  obtain ⟨b, h₁, h₂⟩ := h
  let f (z) := boolSign (H z)
  have he₁ : lift t f 0 = boolSign b := by
    simp [lift, average, f, fun p => h₁ _ (slice_level hk p), expUnif_const]
  have he₂ : lift t f (-1) = boolSign (!b) := by
    have he : (t : ℝ) + -1 = ((t - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub ht]; push_cast; ring
    simp [lift, average, f, he, fun p => h₂ _ (slice_level (by omega : t - 1 ≤ k) p), expUnif_const]
  have hh := jump_approximation m r hr (lift_le (f := f) (by simp [f]) t)
  rw [he₁, he₂] at hh
  change _ ≤ |overlap (raw t m r) f|
  rw [raw_pairing]
  have hlo := (abs_le.mp hh).1
  have hhi := (abs_le.mp hh).2
  cases b <;> norm_num [boolSign] at hlo hhi <;>
    linarith [le_abs_self (functional m r (lift t f)), neg_le_abs (functional m r (lift t f))]

end FormulaComposition.Smooth.Grid
