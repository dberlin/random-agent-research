module
public import LiftedFrequency
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

@[expose] public section
namespace GrowingBudget.FreqModel
open Finset

variable {m d : ℕ} {ι : Type} [Fintype ι]

private theorem collision_lt {a b : ℕ} (hab : a < b) (hb : b < 2^m) :
    ((bin d).filter fun q => a % q = b % q).card ≤ m := by
  let s := (bin d).filter fun q => a % q = b % q
  have sub : s ⊆ (b-a).primeFactors := by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2, (Nat.modEq_iff_dvd' hab.le).mp he, by omega⟩
  have h : 2^s.card ≤ b-a := calc
    _ = ∏ _p ∈ s, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (sub hp)).two_le
    _ ≤ b-a := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ sub).trans
      (Nat.prod_primeFactors_dvd _))
  by_contra! h'
  have : 2^m ≤ 2^s.card := Nat.pow_le_pow_right (by decide) h'.le
  omega

/-- Off-diagonal collisions in a binary digit set reduced modulo `q`. -/
def excess (f : ι → ℕ) (q : ℕ) : ℕ :=
  ∑ i, ∑ j, if f i ≠ f j ∧ f i % q = f j % q then 1 else 0

private theorem count_excess (f : ι → ℕ) (h : ∀ i, f i < 2^m) :
    ∑ q ∈ bin d, excess f q ≤ Fintype.card ι * (Fintype.card ι * m) := by
  classical
  have bound (i j) : (∑ q ∈ bin d, if f i ≠ f j ∧ f i % q = f j % q then 1 else 0) ≤ m := by
    rcases lt_trichotomy (f i) (f j) with lt | eq | gt
    · simpa [lt.ne,sum_boole] using collision_lt (d := d) lt (h j)
    · simp [eq]
    · simpa [gt.ne',sum_boole,eq_comm (a := f i % _)] using collision_lt (d := d) gt (h i)
  unfold excess
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, m := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun j _ => bound i j
    _ = _ := by simp

/-- Except for at most `|ι| m` primes, the full collision count is at
most twice the number of possible rows, including the diagonal. -/
theorem typical_collisions (d : ℕ) (f : ι → ℕ) (inj : Function.Injective f)
    (h : ∀ i, f i < 2^m) [Nonempty ι] :
    ∃ S : Finset ℕ, S.card ≤ Fintype.card ι * m ∧ ∀ q ∉ S, q ∈ bin d →
      (∑ i, ∑ j, if f i % q = f j % q then 1 else 0) ≤ 2 * Fintype.card ι := by
  classical
  let S := (bin d).filter fun q => Fintype.card ι < excess f q
  refine ⟨S,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := ι))
    calc
      _ = ∑ _q ∈ S, Fintype.card ι := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ q ∈ S, excess f q := sum_le_sum fun _ hq => (mem_filter.mp hq).2.le
      _ ≤ ∑ q ∈ bin d, excess f q := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := count_excess f h
  intro q hn hq
  have ha : excess f q ≤ Fintype.card ι := not_lt.mp fun hlt => hn (mem_filter.mpr ⟨hq,hlt⟩)
  have dec (i j : ι) : (if f i % q = f j % q then 1 else 0 : ℕ) =
      (if f i ≠ f j ∧ f i % q = f j % q then 1 else 0) + if i = j then 1 else 0 := by
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,inj.ne hij]
  simp only [dec,sum_add_distrib]
  rw [two_mul]
  apply Nat.add_le_add ha
  simp

#print axioms typical_collisions
end GrowingBudget.FreqModel
