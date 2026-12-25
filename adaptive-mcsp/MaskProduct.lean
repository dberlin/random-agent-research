module

public import WindowFiber
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {X Y R q Q : ℕ}

/-- Apply the window at `x` to the word of row outputs selected by `y`. -/
def maskProduct (b : Fin (X + R) → Bool) (v : Fin Y → Fin R → Bool)
    (a : Fin X × Fin Y) : Bool := windowParity b (v a.2) a.1

theorem windowParity_sign_mul (b : Fin (X + R) → Bool) (v w : Fin R → Bool) (x : Fin X) :
    sign (windowParity b v x) * sign (windowParity b w x) =
      sign (windowParity b (fun i => v i ^^ w i) x) := by
  simp only [← prod_sign_windowParity, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases v i <;> cases w i <;> cases b (windowIndex x i) <;> decide

variable (b : Fin (X + R) → Bool) (v w : Fin Y → Fin R → Bool)
    (hb : ∀ r : Fin R → Bool, (∃ i, r i = true) →
      (q : ℤ) * |∑ x, sign (windowParity b r x)| ≤ X)
    (he : q * (univ.filter fun y => v y = w y).card ≤ Y)

include hb he in
theorem maskProduct_dot_le :
    (q : ℤ) * |dot univ (maskProduct b v) (maskProduct b w)| ≤ 2 * (X : ℤ) * Y := by
  let f (y : Fin Y) := ∑ x : Fin X, sign (windowParity b (v y) x) * sign (windowParity b (w y) x)
  have bound (y : Fin Y) : (q : ℤ) * |f y| ≤ X + (if v y = w y then (q : ℤ) * X else 0) := by
    split
    next h =>
      have hf : f y = X := by
        unfold f
        rw [h]
        have sq (z : Bool) : sign z * sign z = 1 := by cases z <;> decide
        simp [sq]
      rw [hf, abs_of_nonneg (Int.natCast_nonneg X)]
      exact le_add_of_nonneg_left (Int.natCast_nonneg X)
    next h =>
      simp only [add_zero, f, windowParity_sign_mul]
      apply hb
      by_contra hn
      apply h
      funext i
      have hi : (v y i ^^ w y i) ≠ true := fun ht => hn ⟨i, ht⟩
      revert hi
      cases v y i <;> cases w y i <;> decide
  have hc : (q : ℤ) * (univ.filter fun y => v y = w y).card ≤ Y := by exact_mod_cast he
  unfold dot maskProduct
  rw [Fintype.sum_prod_type_right]
  change (q : ℤ) * |∑ y, f y| ≤ _
  calc
    _ ≤ (q : ℤ) * ∑ y, |f y| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg q)
    _ ≤ ∑ y, ((X : ℤ) + if v y = w y then (q : ℤ) * X else 0) := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => bound y
    _ = (Y : ℤ) * X + (q * ((univ.filter fun y => v y = w y).card : ℤ)) * X := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ ≤ (Y : ℤ) * X + Y * X := add_le_add_right (mul_le_mul_of_nonneg_right hc
      (Int.natCast_nonneg X)) _
    _ = _ := by ring

/-- Ignoring a finite address component repeats the entire signed inner product. -/
theorem dot_pad (P : Type) [Fintype P] {A : Type} [Fintype A] (f g : A → Bool) :
    dot univ (fun a : A × P => f a.1) (fun a => g a.1) =
      (Fintype.card P : ℤ) * dot univ f g := by
  simp [dot, Fintype.sum_prod_type_right]

theorem coherence_pad (P : Type) [Fintype P] {A : Type} [Fintype A] {f g : A → Bool}
    {c : ℤ} (h : c * |dot univ f g| ≤ Fintype.card A) :
    c * |dot univ (fun a : A × P => f a.1) (fun a => g a.1)| ≤ Fintype.card (A × P) := by
  rw [dot_pad, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_left_comm,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card A : ℤ)]
  exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

include hb he in
theorem maskProduct_coherence (hq : q = 4 * Q ^ 2) :
    (2 : ℤ) * Q ^ 2 * |dot univ (maskProduct b v) (maskProduct b w)| ≤
      Fintype.card (Fin X × Fin Y) := by
  have h := maskProduct_dot_le b v w hb he
  rw [hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 2 by decide)
  convert h using 1 <;> ring

#check windowParity_sign_mul
#print axioms windowParity_sign_mul
#check maskProduct_dot_le
#print axioms maskProduct_dot_le
#check dot_pad
#print axioms dot_pad
#check coherence_pad
#print axioms coherence_pad
#check maskProduct_coherence
#print axioms maskProduct_coherence

end AdaptiveMCSP
