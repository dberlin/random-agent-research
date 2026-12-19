module

public import WalshMenu
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Noise
noncomputable section
open Finset Walsh

variable {a B : ℕ} {R S : Type} [Fintype R] [Fintype S]

/-- On the promise the expected signed payoff is at least `|c| / 3`.
    Off the promise the worst possible loss relative to that is `t / 12`. -/
private theorem signed_payoff (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (predict : R → Bool) (t c : ℝ) (ht : 0 ≤ t)
    (hpos : t / 16 ≤ c → 2 ≤ 3 * ∑ r, if predict r then w r else 0)
    (hneg : c ≤ -t / 16 → 2 ≤ 3 * ∑ r, if predict r then 0 else w r) :
    |c| - t / 4 ≤ 3 * ∑ r, w r * (sign (predict r) * c) := by
  let P := ∑ r, if predict r then w r else 0
  let Q := ∑ r, if predict r then 0 else w r
  have hp : 0 ≤ P := sum_nonneg fun r _ => by split <;> simp [hw]
  have hq : 0 ≤ Q := sum_nonneg fun r _ => by split <;> simp [hw]
  have hpq : P + Q = 1 := by
    unfold P Q
    rw [← sum_add_distrib, ← hw1]
    exact sum_congr rfl fun r _ => by cases predict r <;> simp
  have he : (∑ r, w r * (sign (predict r) * c)) = (P - Q) * c := by
    unfold P Q
    rw [← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun r _ => by cases predict r <;> simp [sign]
  rw [he, ← mul_assoc]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    by_cases h : t / 16 ≤ c
    · have h₁ : 1 ≤ 3 * (P - Q) := by linarith only [hpq, hpos h]
      linarith only [ht, mul_le_mul_of_nonneg_right h₁ hc]
    · have h₁ : -3 ≤ 3 * (P - Q) := by linarith only [hpq, hp]
      linarith only [h, mul_le_mul_of_nonneg_right h₁ hc]
  · rw [abs_of_nonpos hc]
    by_cases h : c ≤ -t / 16
    · have h₁ : 3 * (P - Q) ≤ -1 := by linarith only [hpq, hneg h]
      linarith only [ht, mul_le_mul_of_nonpos_right h₁ hc]
    · have h₁ : 3 * (P - Q) ≤ 3 := by linarith only [hpq, hq]
      linarith only [h, mul_le_mul_of_nonpos_right h₁ hc]

private theorem expected_score (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (p : R → (Bits a → Bool) → Bits a → Bool)
    (hpos : ∀ x i, Real.sqrt ((2 : ℝ)^a) / 16 ≤ corr x i →
      2 ≤ 3 * ∑ r, if p r x i then w r else 0)
    (hneg : ∀ x i, corr x i ≤ -Real.sqrt ((2 : ℝ)^a) / 16 →
      2 ≤ 3 * ∑ r, if p r x i then 0 else w r) :
    (Fintype.card (Bits a → Bool) : ℝ) * (2 : ℝ)^a * Real.sqrt ((2 : ℝ)^a) / 12 ≤
      ∑ r, w r * ∑ x, score (p r x) x := by
  let t := Real.sqrt ((2 : ℝ)^a)
  let N : ℝ := Fintype.card (Bits a → Bool)
  have row (i : Bits a) : N * t / 12 ≤
      ∑ x, ∑ r, w r * (sign (p r x i) * corr x i) := by
    have h := sum_le_sum (s := univ) fun x _ => signed_payoff w hw hw1
      (fun r => p r x i) t (corr x i) (Real.sqrt_nonneg _) (hpos x i) (hneg x i)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
    linarith only [h, abs_corr i]
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at h
  have hc : (Fintype.card (Bits a) : ℝ) = (2 : ℝ)^a := by simp [Bits]
  rw [hc] at h
  calc
    _ = (2 : ℝ)^a * (N * t / 12) := by unfold N t; ring
    _ ≤ _ := h
    _ = _ := by
      simp only [score, mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm

/-- A randomized menu predicting every sufficiently biased Walsh coefficient
    with probability at least two thirds needs linearly many message bits.
    Both the choice of the message and its interpretation may use the tape. -/
theorem walsh_menu (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (send : R → (Bits a → Bool) → S) (out : R → S → Bits a → Bool)
    (hcard : Fintype.card S ≤ 2 ^ B)
    (hpos : ∀ x i, Real.sqrt ((2 : ℝ)^a) / 16 ≤ corr x i →
      2 ≤ 3 * ∑ r, if out r (send r x) i then w r else 0)
    (hneg : ∀ x i, corr x i ≤ -Real.sqrt ((2 : ℝ)^a) / 16 →
      2 ≤ 3 * ∑ r, if out r (send r x) i then 0 else w r) :
    2^a ≤ 576 * B := by
  let m := (2 : ℝ)^a
  let t := Real.sqrt m
  let N : ℝ := Fintype.card (Bits a → Bool)
  let u := 1 / (12 * t)
  have ht : 0 < t := by unfold t m; positivity
  have ht₂ : t^2 = m := Real.sq_sqrt (by unfold m; positivity)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have h := expected_score w hw hw1 (fun r x => out r (send r x)) hpos hneg
  have bound : N * (m / 144) ≤ N * (B + m / 288) := by
    calc
      _ = u * (N * m * t / 12) := by unfold u; field_simp; ring
      _ ≤ u * ∑ r, w r * ∑ x, score (out r (send r x)) x :=
        mul_le_mul_of_nonneg_left h (by unfold u; positivity)
      _ ≤ ∑ r, w r * (N * (B + u^2 * m^2 / 2)) := by
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (menu_score (send r) (out r) u hcard) (hw r)
      _ = _ := by
        have hu : u^2 * m^2 / 2 = m / 288 := by
          unfold u
          rw [← ht₂]
          field_simp
          ring
        rw [← sum_mul, hw1, one_mul, hu]
  have hb := le_of_mul_le_mul_left bound hN
  have result : m ≤ 576 * (B : ℝ) := by linarith only [hb, Nat.cast_nonneg (α := ℝ) B]
  unfold m at result
  exact_mod_cast result

end
end Noise
