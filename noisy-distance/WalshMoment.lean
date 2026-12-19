module

public import WalshBit
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Noise
noncomputable section
open Finset

/-- Agreements minus disagreements with the specified Walsh row. -/
def corr {a : ℕ} (x : Bits a → Bool) (i : Bits a) : ℝ :=
  ∑ j, if x j = walshBit i j then (1 : ℝ) else -1

namespace Walsh

/-- Sign of a prediction: `true` predicts positive correlation. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]

theorem corr_eq {a : ℕ} (x : Bits a → Bool) (i : Bits a) :
    corr x i = ∑ j, sign (x j) * sign (walshBit i j) := by
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> cases walshBit i j <;> simp [sign]

variable {I : Type} [Fintype I] [DecidableEq I]

private def walk (v : I → Bool) (s : Finset I) (x : I → Bool) : ℝ :=
  ∑ j ∈ s, sign (x j) * sign (v j)

/-- Pair each cube point with the point obtained by flipping just the new coordinate. -/
private theorem pair_step (v : I → Bool) (s : Finset I) (i : I) (hi : i ∉ s)
    (F : ℝ → ℝ) :
    2 * ∑ x, F (walk v (insert i s) x) =
      ∑ x, (F (walk v s x + 1) + F (walk v s x - 1)) := by
  let flip : (I → Bool) → I → Bool := fun x j => if j = i then !(x j) else x j
  have inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases h : j = i <;> simp [flip, h]
  let e : (I → Bool) ≃ (I → Bool) := ⟨flip, flip, inv, inv⟩
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [← e.sum_comp (fun x => F (walk v (insert i s) x))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hs : walk v s (flip x) = walk v s x := by
    refine sum_congr rfl fun j hj => ?_
    simp [flip, show j ≠ i from fun h => hi (h ▸ hj)]
  have step (y : I → Bool) : walk v (insert i s) y =
      walk v s y + sign (y i) * sign (v i) := by rw [walk, sum_insert hi, add_comm]; rfl
  change F (walk v (insert i s) (flip x)) + _ = _
  rw [step, step, hs, show flip x i = !(x i) by simp [flip]]
  cases x i <;> cases v i <;> simp [sign, sub_eq_add_neg, add_comm]

private theorem moments (v : I → Bool) (s : Finset I) :
    (∑ x, walk v s x ^ 2) = (Fintype.card (I → Bool) : ℝ) * s.card ∧
    (∑ x, walk v s x ^ 4) = (Fintype.card (I → Bool) : ℝ) *
      (3 * (s.card : ℝ) ^ 2 - 2 * s.card) := by
  induction s using Finset.induction_on with
  | empty => simp [walk]
  | @insert i s hi ih =>
    have p₂ (y : ℝ) : (y + 1)^2 + (y - 1)^2 = 2 * y^2 + 2 := by ring
    have p₄ (y : ℝ) : (y + 1)^4 + (y - 1)^4 = 2 * y^4 + 12 * y^2 + 2 := by ring
    have h₂ := pair_step v s i hi (fun y => y^2)
    have h₄ := pair_step v s i hi (fun y => y^4)
    simp only [p₂, p₄, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      card_univ, ih.1, ih.2] at h₂ h₄
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [h₂]
    · linarith only [h₄]

/-- Quartic minorant for the absolute value, with a double contact at `2*t`. -/
private theorem abs_minorant (t y : ℝ) (ht : 0 ≤ t) :
    12 * t^2 * y^2 - y^4 ≤ 16 * t^3 * |y| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg y) (sq_nonneg (|y| - 2*t)))
    (show 0 ≤ |y| + 4*t by positivity)
  rw [← sq_abs y, show y^4 = |y|^4 by rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, pow_mul, sq_abs]]
  linarith only [h]

/-- Unnormalized first absolute moment of one row under uniform inputs. -/
theorem abs_corr {a : ℕ} (i : Bits a) :
    (Fintype.card (Bits a → Bool) : ℝ) * Real.sqrt ((2 : ℝ)^a) / 2 ≤
      ∑ x, |corr x i| := by
  let t := Real.sqrt ((2 : ℝ)^a)
  let N : ℝ := Fintype.card (Bits a → Bool)
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : ((univ : Finset (Bits a)).card : ℝ) = t^2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)^a)]
    simp [Bits]
  have hm := moments (walshBit i) univ
  rw [ht₂] at hm
  have h := sum_le_sum (s := univ) fun x _ =>
    abs_minorant t (walk (walshBit i) univ x) ht.le
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hm.1, hm.2] at h
  simp_rw [corr_eq]
  change N * t / 2 ≤ ∑ x, |walk (walshBit i) univ x|
  apply le_of_mul_le_mul_left _ (show 0 < 16 * t^3 by positivity)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  linarith only [h, mul_nonneg hN (sq_nonneg t), mul_nonneg hN (show 0 ≤ t^4 by positivity)]

end Walsh
end
end Noise
