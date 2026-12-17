import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite inequalities for the mixed-frequency moment and the signed sieve.
The variables in `compensation` index an entire frequency fiber, not a
product of independent numerator sets. Independence is used only for shifts. -/

namespace LeastPrimeBitBounds
open Finset

/-- Independent compensating translations on a finite fiber.  A translation
may change many coordinates, provided each retained observable sees only its
own shift.  The shift sets need not have the same size. -/
theorem compensation {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (move : ((i : I) → A i) → Equiv.Perm X) (w : I → X → ℝ)
    (g : (i : I) → X → A i → ℝ) (u : I → ℝ)
    (shift : ∀ a i x, w i (move a x) = g i x (a i))
    (pos : ∀ i x a, 0 ≤ g i x a)
    (bound : ∀ i x, ∑ a, g i x a ≤ Fintype.card (A i) * u i) :
    (∑ x, ∏ i, w i x) ≤ Fintype.card X * ∏ i, u i := by
  classical
  let D := (i : I) → A i
  have hD : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = ∑ _a : D, ∑ x, ∏ i, w i x := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ a : D, ∑ x, ∏ i, w i (move a x) := by
      apply sum_congr rfl
      intro a _
      exact (Equiv.sum_comp (move a) (fun x => ∏ i, w i x)).symm
    _ = ∑ x, ∏ i, ∑ a, g i x a := by
      simp_rw [shift]
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => (Fintype.prod_sum (fun i => g i x)).symm)
    _ ≤ ∑ _x : X, ∏ i, (Fintype.card (A i) : ℝ) * u i := by
      apply sum_le_sum
      intro x _
      have aux (s : Finset I) : (∏ i ∈ s, ∑ a, g i x a) ≤
          ∏ i ∈ s, (Fintype.card (A i) : ℝ) * u i := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [prod_insert hi, prod_insert hi]
          exact mul_le_mul (bound i x) ih
            (prod_nonneg (fun j _ => sum_nonneg (fun a _ => pos j x a)))
            ((sum_nonneg (fun a _ => pos i x a)).trans (bound i x))
      exact aux univ
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, prod_mul_distrib, D,
        Fintype.card_pi, Nat.cast_prod]
      ring

/-- The alternating sum on a band containing `n` divisors. -/
def trunc (n r : ℕ) : ℝ := ∑ j ∈ range (r + 1), (-1 : ℝ)^j * n.choose j

private theorem trunc_succ (n r : ℕ) :
    trunc (n+1) r = (-1 : ℝ)^r * n.choose r := by
  induction r with
  | zero => simp [trunc]
  | succ r ih =>
    unfold trunc at *
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem trunc_zero (r : ℕ) : trunc 0 r = 1 := by
  unfold trunc
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), Nat.cast_zero, mul_zero]

/-- Exact indicator, upper sum, and error term for one set of bands. -/
structure Sieve where
  val : ℝ
  upper : ℝ
  err : ℝ
  nonneg : 0 ≤ val
  major : val ≤ upper
  minor : upper - val ≤ err

/-- Even truncation is an upper bound, and deleting its last term gives a
lower bound. The zero-divisor case is included. -/
def band (n j : ℕ) : Sieve where
  val := if n = 0 then 1 else 0
  upper := trunc n (2*j)
  err := n.choose (2*j)
  nonneg := by split <;> simp
  major := by
    cases n with
    | zero => simp [trunc_zero]
    | succ n =>
      simp only [trunc_succ, pow_mul, neg_one_sq, one_pow, one_mul,
        Nat.succ_ne_zero, ite_false]
      exact Nat.cast_nonneg _
  minor := by
    cases n with
    | zero =>
      simp only [trunc_zero, ite_true, sub_self]
      exact Nat.cast_nonneg _
    | succ n =>
      simp only [trunc_succ, pow_mul, neg_one_sq, one_pow, one_mul,
        Nat.succ_ne_zero, ite_false, sub_zero]
      cases 2*j with
      | zero => simp
      | succ r =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)

namespace Sieve

theorem upper_nonneg (s : Sieve) : 0 ≤ s.upper := s.nonneg.trans s.major

theorem err_nonneg (s : Sieve) : 0 ≤ s.err := (sub_nonneg.mpr s.major).trans s.minor

/-- Combining bands propagates one error at a time, multiplied by the
upper sums for every other band. -/
def join (a b : Sieve) : Sieve where
  val := a.val * b.val
  upper := a.upper * b.upper
  err := a.err * b.upper + a.upper * b.err
  nonneg := mul_nonneg a.nonneg b.nonneg
  major := mul_le_mul a.major b.major b.nonneg a.upper_nonneg
  minor := by
    have ha := mul_le_mul_of_nonneg_right a.minor b.upper_nonneg
    have hb := mul_le_mul_of_nonneg_left b.minor a.nonneg
    have hc := mul_le_mul_of_nonneg_right a.major b.err_nonneg
    linarith only [ha, hb, hc]

def empty : Sieve := ⟨1, 1, 0, zero_le_one, le_rfl, by simp⟩

/-- A band description records its hit count and half its even cutoff. -/
def bands (l : List (ℕ × ℕ)) : Sieve :=
  l.foldr (fun b s => join (band b.1 b.2) s) empty

/-- Only the low-band error has to be charged outside the signed test. -/
theorem signed_bound (lo hi : Sieve) :
    lo.upper * (hi.upper - hi.err) ≤ lo.val * hi.val + lo.err * hi.upper := by
  have ha := mul_le_mul_of_nonneg_left hi.minor lo.upper_nonneg
  have hb := mul_le_mul_of_nonneg_right lo.minor hi.nonneg
  have hc := mul_le_mul_of_nonneg_left hi.major lo.err_nonneg
  linarith only [ha, hb, hc]

end Sieve

/-- Summing the two-scale bound over the distinguished primes. The weights
include the divisibility indicator and the prime normalization. -/
theorem prime_charge {P : Type} [Fintype P] (lo : Sieve) (hi : P → Sieve)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    lo.upper * ((∑ p, w p * (hi p).upper) - ∑ p, w p * (hi p).err) ≤
      (∑ p, w p * (lo.val * (hi p).val)) + lo.err * ∑ p, w p * (hi p).upper := by
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  linarith only [mul_le_mul_of_nonneg_left (lo.signed_bound (hi p)) (hw p)]

/-- The signed test is `neg - reward`.  On accepted rectangles the negative
class contribution `neg` can come only from the exception budget `loss`.
The skewed reward need not be an indicator and `neg` can have either sign. -/
theorem cover_charge {X R : Type} [Fintype X] [Fintype R] [DecidableEq X]
    (cover : R → Finset X) (reward neg loss : X → ℝ) (L ξ : ℝ)
    (pos : ∀ x, 0 ≤ loss x) (slack : 0 ≤ ξ)
    (mult : ∀ x, (∑ i, if x ∈ cover i then (1 : ℝ) else 0) ≤ L)
    (onCover : ∀ i, ∀ x ∈ cover i, neg x ≤ loss x)
    (disc : ∀ i, -(∑ x ∈ cover i, (neg x - reward x)) ≤ (cover i).card * ξ) :
    (∑ i, ∑ x ∈ cover i, reward x) ≤ L * ((∑ x, loss x) + Fintype.card X * ξ) := by
  calc
    _ ≤ ∑ i, ∑ x ∈ cover i, (loss x + ξ) := by
      apply sum_le_sum
      intro i _
      have h := disc i
      rw [sum_sub_distrib] at h
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [h, sum_le_sum (s := cover i) (onCover i)]
    _ = ∑ x, (∑ i, if x ∈ cover i then (1 : ℝ) else 0) * (loss x + ξ) := by
      simp only [sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset R))]
      simp [sum_ite_mem]
    _ ≤ ∑ x, L * (loss x + ξ) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (mult x) (add_nonneg (pos x) slack))
    _ = _ := by rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

#print axioms compensation
#print axioms band
#print axioms Sieve.bands
#print axioms Sieve.signed_bound
#print axioms prime_charge
#print axioms cover_charge
end LeastPrimeBitBounds
