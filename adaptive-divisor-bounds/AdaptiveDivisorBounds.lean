module
public import AdaptiveMachine
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite estimates for adaptive embedded rectangles. All counts are unnormalized;
`w` is the lower bound on the logarithm of a prime, not the window length. -/
namespace AdaptiveDivisorBounds
open Finset

private theorem product_dvd (P : Finset ℕ) {z : ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (divides : ∀ p ∈ P, p ∣ z) :
    (∏ p ∈ P, p) ∣ z := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have sub : ∀ q ∈ P, Nat.Prime q := fun q hq => prime q (mem_insert_of_mem hq)
    have cop : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (prime p (mem_insert_self _ _)) (sub q hq)).mpr
        (fun eq => hp (eq.symm ▸ hq))
    rw [prod_insert hp]
    exact cop.mul_dvd_of_dvd_of_dvd (divides p (mem_insert_self _ _))
      (ih sub (fun q hq => divides q (mem_insert_of_mem hq)))

/-- A single nonzero difference has few distinct prime divisors in the band. -/
theorem difference_bound (P : Finset ℕ) {m w z : ℕ}
    (band : ∀ p ∈ P, Nat.Prime p ∧ 2^w ≤ p)
    (pos : 0 < z) (small : z < 2^m) (divides : ∀ p ∈ P, p ∣ z) :
    w * P.card < m := by
  have h : 2^(w * P.card) < (2:ℕ)^m := calc
    _ = ∏ _p ∈ P, (2:ℕ)^w := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ P, p := prod_le_prod fun p hp => (band p hp).2
    _ ≤ z := Nat.le_of_dvd pos (product_dvd P (fun p hp => (band p hp).1) divides)
    _ < _ := small
  exact lt_of_not_ge fun he => h.not_ge (Nat.pow_le_pow_right (by decide) he)

/-- Ordered collisions, omitting the diagonal. -/
def excess (X : Finset ℕ) (p : ℕ) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ X, if x ≠ y ∧ x % p = y % p then 1 else 0

/-- The average residue collision estimate after clearing both denominators. -/
theorem collision_count (P X : Finset ℕ) {m w : ℕ}
    (band : ∀ p ∈ P, Nat.Prime p ∧ 2^w ≤ p)
    (small : ∀ x ∈ X, x < 2^m) :
    w * (∑ p ∈ P, excess X p) ≤ X.card^2 * m := by
  have pair : ∀ x ∈ X, ∀ y ∈ X,
      w * (∑ p ∈ P, if x ≠ y ∧ x % p = y % p then 1 else 0) ≤ m := by
    intro x hx y hy
    by_cases eq : x = y
    · simp [eq]
    rw [sum_boole, Nat.cast_id]
    let Q := P.filter fun p => x ≠ y ∧ x % p = y % p
    have sub : ∀ p ∈ Q, Nat.Prime p ∧ 2^w ≤ p := fun p hp => band p (mem_filter.mp hp).1
    rcases lt_or_gt_of_ne eq with h | h
    · apply le_of_lt (difference_bound Q sub (Nat.sub_pos_of_lt h)
        ((Nat.sub_le y x).trans_lt (small y hy)) _)
      intro p hp
      exact (Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hp).2.2
    · apply le_of_lt (difference_bound Q sub (Nat.sub_pos_of_lt h)
        ((Nat.sub_le x y).trans_lt (small x hx)) _)
      intro p hp
      exact (Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hp).2.2.symm
  unfold excess
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _x ∈ X, ∑ _y ∈ X, m := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm, mul_sum]
      exact sum_le_sum (pair x hx)
    _ = _ := by simp [pow_two, mul_assoc]

/-- Bad means more than twice the diagonal count including the diagonal. -/
theorem bad_primes (P X : Finset ℕ) {m w : ℕ} (nonempty : X.Nonempty)
    (band : ∀ p ∈ P, Nat.Prime p ∧ 2^w ≤ p) (small : ∀ x ∈ X, x < 2^m) :
    w * (P.filter fun p => X.card < excess X p).card ≤ X.card * m := by
  let B := P.filter fun p => X.card < excess X p
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr nonempty)
  calc
    _ = w * (∑ _p ∈ B, X.card) := by simp [B, mul_assoc]
    _ ≤ w * (∑ p ∈ B, excess X p) := Nat.mul_le_mul_left w
      (sum_le_sum fun _ hp => le_of_lt (mem_filter.mp hp).2)
    _ ≤ w * (∑ p ∈ P, excess X p) := Nat.mul_le_mul_left w
      (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ X.card^2 * m := collision_count P X band small
    _ = _ := by ring

/-- For a fixed point, the partition label distinguishes the rectangles through
it. The label may be reused in disjoint forests. -/
theorem overlap {α ι : Type} (R : Finset ι) (body : ι → Finset α) (k : ℕ)
    (label : ι → Fin (2*k))
    (unique : ∀ i ∈ R, ∀ j ∈ R, label i = label j → ∀ x ∈ body i, x ∈ body j → i = j)
    (x : α) [DecidableEq α] : (R.filter fun i => x ∈ body i).card ≤ 2*k := by
  suffices (R.filter fun i => x ∈ body i).card ≤ (univ : Finset (Fin (2*k))).card by
    simpa using this
  apply card_le_card_of_injOn label
  · exact fun _ _ => mem_univ _
  · intro i hi j hj eq
    obtain ⟨hi, xi⟩ := mem_filter.mp hi
    obtain ⟨hj, xj⟩ := mem_filter.mp hj
    exact unique i hi j hj eq x xi xj

/-- Each retained point may select its own feet. A union bound smaller than
half the marked set still leaves a point good for every candidate pair. -/
theorem simultaneous_good {α ι : Type} [DecidableEq α]
    (marked retained : Finset α) (feet : Finset ι) (bad : ι → Finset α)
    (cover : marked.card ≤ 2 * retained.card)
    (budget : 2 * (∑ i ∈ feet, (bad i).card) < marked.card) :
    ∃ x ∈ retained, ∀ i ∈ feet, x ∉ bad i := by
  by_contra! h
  have sub : retained ⊆ feet.biUnion bad := by
    intro x hx
    exact mem_biUnion.mpr (h x hx)
  have bound := (card_le_card sub).trans card_biUnion_le
  exact budget.not_ge (cover.trans (Nat.mul_le_mul_left 2 bound))

#print axioms difference_bound
#print axioms collision_count
#print axioms bad_primes
#print axioms overlap
#print axioms simultaneous_good
end AdaptiveDivisorBounds
