module

public import FormulaComposition.CompleteTriples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Count

open Finset Blocks
open scoped Classical
noncomputable section

variable {X Z A : Type} [Fintype X] [Fintype Z]

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simp [bit, hp]; split <;> norm_num

theorem mean_bit (P : X → Prop) : expUnif (fun x => bit (P x)) = prob P := rfl

theorem prob_card (P : X → Prop) [DecidablePred P] : prob P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  unfold prob expUnif
  convert (show (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card X =
    ((univ.filter P).card : ℝ) / Fintype.card X by simp) using 1
  congr!

theorem prob_nonneg (P : X → Prop) : 0 ≤ prob P := by rw [prob_card]; positivity

theorem mean_lower [Nonempty X] (f : X → ℝ) {r : ℝ} (h : ∀ x, r ≤ f x) : r ≤ expUnif f :=
  (expUnif_const (X := X) r).symm.le.trans (expUnif_mono h)

theorem mean_upper [Nonempty X] (f : X → ℝ) {r : ℝ} (h : ∀ x, f x ≤ r) : expUnif f ≤ r :=
  (expUnif_mono h).trans (expUnif_const r).le

theorem mean_some [Nonempty X] (f : X → ℝ) {r : ℝ} (h : expUnif f ≤ r) : ∃ x, f x ≤ r := by
  by_contra! hn
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hn i)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at hh
  exact (not_lt_of_ge h) ((lt_div_iff₀ hp).mpr hh)

/-- Updating a fresh uniform coordinate has no effect on the joint law. -/
theorem resample {k : ℕ} (i : Fin k) (f : (Fin k → Z) → ℝ) :
    expUnif (fun z => expUnif (fun x => f (Function.update x i z))) = expUnif f := by
  by_cases he : Nonempty Z
  · let σ (p : Z × (Fin k → Z)) := (p.2 i, Function.update p.2 i p.1)
    have hs : Function.Involutive σ := by intro p; simp [σ]
    have h := mean_equiv (show Equiv.Perm _ from ⟨σ, σ, hs, hs⟩)
      (fun p => f (Function.update p.2 i p.1)) (fun p => f p.2) (fun _ => rfl)
    rw [mean_pair, mean_pair] at h
    exact h.trans (expUnif_const (X := Z) (expUnif f))
  · let _ : IsEmpty Z := not_nonempty_iff.mp he
    let _ : IsEmpty (Fin k → Z) := ⟨fun x => isEmptyElim (x i)⟩
    simp [expUnif]

def paint (g : A → Z → Option Bool) : List A → Z → Bool
  | [], _ => false
  | a :: l, z => (g a z).getD (paint g l z)

/-- Either a bounded list of line overwrites gives the row up to a small
exception set, or there is a slice with very few forced entries. Minimizing
mistakes plus code cost makes the argument robust to corrupted entries. -/
theorem overwrite_or_slice [Nonempty Z] [Nonempty X]
    (g : A → Z → Option Bool) (r : Z → Bool) (a : X → A)
    (mask err : X → Z → Prop) (d : ℕ) (p δ : ℝ)
    (hslack : (d : ℝ) / Fintype.card Z + δ ≤ p / d) (hd : 0 < d)
    (he : expUnif (fun z => prob (fun x => err x z)) ≤ δ)
    (hg : ∀ x z, ¬ err x z → g (a x) z = if mask x z then some (r z) else none) :
    (∃ l : List A, d * l.length ≤ Fintype.card Z ∧
      d * (univ.filter fun z => paint g l z ≠ r z).card ≤ Fintype.card Z) ∨
    ∃ z, prob (fun x => mask x z) ≤ p := by
  let bad (l : List A) (z : Z) := paint g l z ≠ r z
  let loss (l : List A) := (univ.filter (bad l)).card + d * l.length
  have hl : ∃ n, ∃ w, loss w = n := ⟨_, [], rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hl
  have hw' (v : List A) : loss w ≤ loss v := hw.le.trans (Nat.find_min' hl ⟨v, rfl⟩)
  have hw0 := hw' []
  simp only [loss, List.length_nil, mul_zero, add_zero] at hw0
  have hw1 := card_le_univ (univ.filter (bad []))
  by_cases h : d * (univ.filter (bad w)).card ≤ Fintype.card Z
  · exact .inl ⟨w, by omega, h⟩
  right
  by_contra! hn
  have hN : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < d := by positivity
  have step (x : X) : expUnif (fun z => bit (bad w z) * bit (mask x z)) ≤
      (d : ℝ) / Fintype.card Z + prob (err x) := by
    have hh : prob (bad w) ≤ (d : ℝ) / Fintype.card Z + prob (bad (a x :: w)) := by
      rw [prob_card, prob_card, ← add_div]
      apply div_le_div_of_nonneg_right _ hN.le
      have hm := hw' (a x :: w)
      simp only [loss, List.length_cons, Nat.mul_add, Nat.mul_one] at hm
      exact_mod_cast (show (univ.filter (bad w)).card ≤ d + (univ.filter (bad (a x :: w))).card by omega)
    have hi : expUnif (fun z => bit (bad (a x :: w) z) + bit (bad w z) * bit (mask x z)) ≤
        expUnif (fun z => bit (bad w z) + bit (err x z)) := by
      apply expUnif_mono
      intro z
      by_cases hx : err x z
      · simp only [bit, hx, ite_true]; split_ifs <;> norm_num
      · by_cases hm : mask x z <;>
          simp [bad, paint, hg x z hx, hm, bit, hx]
        split <;> norm_num
    rw [expUnif_add, expUnif_add, mean_bit (bad (a x :: w)), mean_bit (bad w), mean_bit (err x)] at hi
    linarith
  have hu := expUnif_mono step
  rw [expUnif_swap, expUnif_add, expUnif_const] at hu
  have ht : expUnif (fun x => prob (err x)) ≤ δ := (expUnif_swap
    (fun x z => bit (err x z))).le.trans he
  have hb : p * prob (bad w) ≤ expUnif (fun z => expUnif (fun x => bit (bad w z) * bit (mask x z))) := by
    rw [← mean_bit, ← expUnif_mul]
    apply expUnif_mono
    intro z
    rw [expUnif_mul, mul_comm p]
    exact mul_le_mul_of_nonneg_left (hn z).le (by unfold bit; split <;> norm_num)
  have hloss : 1 / (d : ℝ) < prob (bad w) := by
    rw [prob_card, div_lt_div_iff₀ hd' hN, one_mul, mul_comm _ (d : ℝ)]
    exact_mod_cast lt_of_not_ge h
  have hp' : 0 < p := by
    have hδ : 0 ≤ δ := (expUnif_nonneg (fun z => prob_nonneg (fun x => err x z))).trans he
    have hh := (le_div_iff₀ hd').mp hslack
    exact lt_of_lt_of_le (mul_pos (add_pos_of_pos_of_nonneg (by positivity) hδ) hd') hh
  have hx := mul_lt_mul_of_pos_left hloss hp'
  rw [← mul_div_assoc, mul_one] at hx
  linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.overwrite_or_slice
