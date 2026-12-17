module
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite profile counts. `ProfileSieve` supplies the analytic estimate;
no equidistribution of a particular row is assumed. -/
@[expose] public section
namespace DivisorProfiles
open Finset

/-- A missing residue contributes the whole squared mean to the variance. -/
theorem missing_mass (p : ℕ) (count : ℕ → ℝ) (mean : ℝ) :
    (((range p).filter fun i => count i = 0).card : ℝ) * mean^2 ≤
      ∑ i ∈ range p, (count i - mean)^2 := by
  classical
  let A := (range p).filter fun i => count i = 0
  calc
    _ = ∑ _i ∈ A, mean^2 := by simp [A]
    _ = ∑ i ∈ A, (count i - mean)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro i _ _
      exact sq_nonneg _)

/-- If a forbidden prime never occurs in the row, the offset solving its
linear congruence lies in an unoccupied residue class of the profile. -/
theorem excluded {p C w a : ℕ} {A : Finset ℕ}
    (row : ∀ x ∈ A, ¬ p ∣ C + w*x) (ha : p ∣ C + w*a) :
    a % p ∉ A.image (· % p) := by
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  have eq : x ≡ a [MOD p] := he
  exact row x hx (Nat.modEq_zero_iff_dvd.mp
    (((Nat.ModEq.refl C).add (eq.mul_left w)).trans (Nat.modEq_zero_iff_dvd.mpr ha)))

private theorem prod_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (d : ℕ)
    (h : ∀ p ∈ P, p ∣ d) : (∏ p ∈ P, p) ∣ d := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp]
    have sub : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (hP p (mem_insert_self _ _)) (sub q hq)).mpr
        (fun eq => hp (eq.symm ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      (ih sub (fun q hq => h q (mem_insert_of_mem hq)))

/-- Finite CRT counting bound (2), allowing the permitted classes to depend
on the profile. The base may be any integer below bins times the product. -/
theorem crt_count (P C : Finset ℕ) (allowed : ℕ → Finset ℕ) (bins : ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p)
    (bound : ∀ c ∈ C, c < bins * ∏ p ∈ P, p)
    (valid : ∀ c ∈ C, ∀ p ∈ P, c % p ∈ allowed p) :
    C.card ≤ bins * ∏ p ∈ P, (allowed p).card := by
  classical
  let M := ∏ p ∈ P, p
  have pos : 0 < M := prod_pos fun p hp => (primes p hp).pos
  let code : ℕ → ℕ × ((p : ℕ) → p ∈ P → ℕ) := fun c => (c / M, fun p _ => c % p)
  have uniq : ∀ a b, a ≤ b → code a = code b → a = b := by
    intro a b ab eq
    have div : a / M = b / M := congrArg Prod.fst eq
    have rem : a % M = b % M := by
      change a ≡ b [MOD M]
      rw [Nat.modEq_iff_dvd' ab]
      apply prod_dvd P primes
      intro p hp
      apply (Nat.modEq_iff_dvd' ab).mp
      exact congrArg (fun z : ℕ × ((i : ℕ) → i ∈ P → ℕ) => z.2 p hp) eq
    have h := Nat.div_add_mod a M
    rw [div, rem, Nat.div_add_mod] at h
    exact h.symm
  suffices C.card ≤ ((range bins) ×ˢ (P.pi allowed)).card by
    simpa only [card_product, card_range, card_pi] using this
  apply card_le_card_of_injOn code
  · intro c hc
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (bound c hc)),
      mem_pi.mpr (valid c hc)⟩
  · intro a _ b _ eq
    rcases le_total a b with h | h
    · exact uniq a b h eq
    · exact (uniq b a h eq.symm).symm

/-- The prime set and the missing-class sets can be chosen anew for each
profile. Only the resulting numerical cap must be uniform. -/
theorem profile_count (C : Finset ℕ) (row : ℕ → Finset ℕ) (cap : ℕ)
    (witness : ∀ A ∈ C.image row, ∃ (P : Finset ℕ) (allowed : ℕ → Finset ℕ) (bins : ℕ),
      (∀ p ∈ P, Nat.Prime p) ∧ (bins * ∏ p ∈ P, (allowed p).card) ≤ cap ∧
      ∀ c ∈ C, row c = A → c < bins * (∏ p ∈ P, p) ∧ ∀ p ∈ P, c % p ∈ allowed p) :
    C.card ≤ cap * (C.image row).card := by
  apply card_le_mul_card_image C cap
  intro A hA
  obtain ⟨P, allowed, bins, hp, cost, h⟩ := witness A hA
  apply le_trans _ cost
  apply crt_count P _ allowed bins hp
  · intro c hc
    exact (h c (mem_filter.mp hc).1 (mem_filter.mp hc).2).1
  · intro c hc
    exact (h c (mem_filter.mp hc).1 (mem_filter.mp hc).2).2

#print axioms missing_mass
#print axioms excluded
#print axioms crt_count
#print axioms profile_count
end DivisorProfiles
