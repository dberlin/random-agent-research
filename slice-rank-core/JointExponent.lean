module

public import JointBudget

@[expose] public section
namespace SliceCore.Block.Joint

/-- Twice the successive increments of the exponent in Theorem 22. -/
def increment : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | i+2 => 2 + slope (i+1)

theorem increment_double (i : ℕ) : increment (i+4) = 2 * increment (i+2) := by
  rw [increment, increment, slope]
  omega

theorem power_sum (n : ℕ) : twicePower n = ∑ i ∈ Finset.range n, increment i := by
  induction n with
  | zero => simp [twicePower]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    match n with
    | 0 => rfl
    | 1 => rfl
    | i+2 => rw [twicePower, increment]

private theorem power_step (n : ℕ) : twicePower (n+4) = 2 * twicePower (n+2) + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power_sum, Finset.sum_range_succ, ← power_sum, increment_double, ih,
      power_sum (n+3), Finset.sum_range_succ, ← power_sum]
    omega

/-- Closed forms for both parities, in particular the asserted exponential
order of growth. These are the exponents in the squared family estimate. -/
theorem power_parities (u : ℕ) :
    twicePower (2*u+2) + 3 = 7 * 2^u ∧ twicePower (2*u+3) + 3 = 10 * 2^u := by
  induction u with
  | zero => exact ⟨rfl,rfl⟩
  | succ u ih =>
    rw [show 2*(u+1)+2 = 2*u+4 by omega, show 2*(u+1)+3 = (2*u+1)+4 by omega,
      power_step (2*u), power_step (2*u+1), show 2*u+1+2 = 2*u+3 by omega, pow_succ]
    omega

#check increment_double
#print axioms increment_double
#check power_sum
#print axioms power_sum
#check power_parities
#print axioms power_parities
end SliceCore.Block.Joint
