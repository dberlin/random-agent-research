import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity

/-! The absence of wraparound used by orthogonality in the ambient sieve.
The parameter m is b-1: the largest permitted position is m-2. -/
namespace SignedDigits

/-- Descending, nonadjacent positions below the two highest bits. -/
inductive Sparse : ℕ → List ℕ → Prop where
  | nil (m : ℕ) : Sparse m []
  | cons {m i : ℕ} {is : List ℕ} : i + 2 ≤ m → Sparse i is → Sparse m (i :: is)

/-- A signed word and its integer value, indexed by its position list. -/
inductive Represents : List ℕ → List ℤ → ℤ → Prop where
  | nil : Represents [] [] 0
  | cons {i : ℕ} {is : List ℕ} {a x : ℤ} {as : List ℤ} :
      (a = -1 ∨ a = 0 ∨ a = 1) → Represents is as x →
      Represents (i :: is) (a :: as) (a * 2^i + x)

variable {m : ℕ} {is : List ℕ} {as bs : List ℤ} {x y : ℤ}

theorem bound (hs : Sparse m is) (hx : Represents is as x) :
    -(2^m) ≤ 3*x ∧ 3*x ≤ 2^m := by
  induction hs generalizing as x with
  | nil m =>
    cases hx
    have hp : 0 < (2:ℤ)^m := by positivity
    omega
  | @cons m i is h _ ih =>
    cases hx with
    | cons ha ht =>
      have htail := ih ht
      have hpow : (2:ℤ)^i * 4 ≤ 2^m := by
        have he : (2:ℕ)^(i+2) ≤ 2^m := Nat.pow_le_pow_right (by decide) h
        rw [pow_add] at he
        exact_mod_cast he
      have hp : 0 < (2:ℤ)^i := by positivity
      rcases ha with rfl | rfl | rfl <;> simp only [neg_mul, one_mul, zero_mul] <;> omega

theorem unique (hs : Sparse m is) (hx : Represents is as x) (hy : Represents is bs x) :
    as = bs := by
  induction hs generalizing as bs x with
  | nil => cases hx; cases hy; rfl
  | @cons m i is _ h ih =>
    cases hx with
    | @cons _ _ a u us ha hu =>
      generalize hval : a * (2:ℤ)^i + u = z at hy
      cases hy with
      | @cons _ _ b v vs hb hv =>
        have hu' := bound h hu
        have hv' := bound h hv
        have hp : 0 < (2:ℤ)^i := by positivity
        have hab : a = b := by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp only [neg_mul, one_mul, zero_mul] at hval <;> omega
        subst b
        have huv := add_left_cancel hval
        subst v
        rw [ih hu hv]

/-- No primality is needed for the digit orthogonality step. -/
theorem unique_mod {p : ℤ} (hp : 2^m ≤ p) (hs : Sparse m is)
    (hx : Represents is as x) (hy : Represents is bs y) (hc : p ∣ x - y) :
    x = y ∧ as = bs := by
  have h₁ := bound hs hx
  have h₂ := bound hs hy
  have hpos : 0 < (2:ℤ)^m := by positivity
  obtain ⟨z, hz⟩ := hc
  have he : x = y := by
    rcases lt_trichotomy z 0 with h | rfl | h
    · have hneg := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ p by omega)
      rw [mul_neg_one] at hneg
      omega
    · rw [mul_zero] at hz; omega
    · have hge := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ p by omega)
      rw [mul_one] at hge
      omega
  subst y
  exact ⟨rfl, unique hs hx hy⟩

#print axioms bound
#print axioms unique
#print axioms unique_mod
end SignedDigits
