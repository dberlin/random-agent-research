module
public import ParitySignal

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical

private theorem residual_le (r e : ℕ) : r%2*e ≤ e := by
  simpa using Nat.mul_le_mul_right e (show r%2 ≤ 1 by omega)

theorem increasing {c e : ℕ} (lt : e < c) : StrictMono (amount c e) := by
  intro i j hij
  calc
    amount c e i < i*c + c := Nat.add_lt_add_left ((residual_le i e).trans_lt lt) _
    _ = (i+1)*c := (Nat.succ_mul i c).symm
    _ ≤ j*c := Nat.mul_le_mul_right c hij
    _ ≤ amount c e j := Nat.le_add_right _ _

theorem surcharge {k d a c e b : ℕ} (big : 128 ≤ k) (even : 8 ∣ k)
    (defd : d = 4*k/11+1) (low : d ≤ a) (lt : e < c)
    (gap : b + amount c e a ≤ amount c e (k-d)) :
    b < amount c e a ∧ d*b ≤ (k-2*d)*amount c e a := by
  have base : d*c ≤ amount c e a :=
    (Nat.mul_le_mul_right c low).trans (Nat.le_add_right _ _)
  have cap : b ≤ (k-2*d)*c := by
    have h := (Nat.add_le_add_left ((increasing lt).monotone low) b).trans gap
    unfold amount at h
    rw [show (k-d)%2 = d%2 by omega, show k-d = (k-2*d)+d by omega,
      Nat.add_mul, Nat.add_assoc] at h
    exact Nat.le_of_add_le_add_right h
  constructor
  · exact cap.trans_lt ((Nat.mul_lt_mul_of_pos_right (show k-2*d < d by omega)
      (show 0 < c by omega)).trans_le base)
  · calc
      d*b ≤ d*((k-2*d)*c) := Nat.mul_le_mul_left d cap
      _ = (k-2*d)*(d*c) := Nat.mul_left_comm _ _ _
      _ ≤ (k-2*d)*amount c e a := Nat.mul_le_mul_left _ base

theorem correction {k d a c e : ℕ} (big : 128 ≤ k) (defd : d = 4*k/11+1)
    (low : d ≤ a) (bound : d*e ≤ (k-2*d)*c) :
    (16*k) * amount c e a ≤ (16*k+33) * (a*c) := by
  unfold amount
  rw [Nat.mul_add, Nat.add_mul (16*k)]
  apply Nat.add_le_add_left
  calc
    16*k*(a%2*e) ≤ 44*d*e := Nat.mul_le_mul (by omega) (residual_le a e)
    _ = 44*(d*e) := Nat.mul_assoc _ _ _
    _ ≤ 44*((k-2*d)*c) := Nat.mul_le_mul_left _ bound
    _ = 44*(k-2*d)*c := (Nat.mul_assoc _ _ _).symm
    _ ≤ 12*k*c := Nat.mul_le_mul_right c (show 44*(k-2*d) < 12*k by omega).le
    _ ≤ 33*a*c := Nat.mul_le_mul_right c (by omega)
    _ = 33*(a*c) := Nat.mul_assoc _ _ _

#check increasing
#print axioms increasing
#check surcharge
#print axioms surcharge
#check correction
#print axioms correction
end PartialComposition.Secret.Linear.ParityPrice
