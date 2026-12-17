module
public import RepairDonors
public import RepairUpper
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset

theorem lower_exponent (n k : ℕ) (hn : 5 ≤ n) (hk : k = 2*n/3) :
    n^3 / 54 ≤ (n-k) * k.choose 2 := by
  have h1 : n ≤ 3 * (n-k) := by omega
  have h2 : n ≤ 2*k := by omega
  have h3 : n ≤ 3*(k-1) := by omega
  have h4 : 3 * 2 ≤ k * (k-1) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : k * (k-1) ≤ 3 * k.choose 2 := by rw [Nat.choose_two_right]; omega
  apply Nat.div_le_of_le_mul
  calc
    n^3 = n * (n*n) := by ring
    _ ≤ 3 * (n-k) * (2*k * (3*(k-1))) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 18 * (n-k) * (k*(k-1)) := by ring
    _ ≤ 18 * (n-k) * (3 * k.choose 2) := Nat.mul_le_mul_left _ h5
    _ = 54 * ((n-k) * k.choose 2) := by ring

theorem upper_exponent (n : ℕ) (hn : 5 ≤ n) :
    (2^n+1)*(2*2^n)^dimension n ≤ 2^(4*n^3) := by
  have h1 : 2^n+1 ≤ 2*2^n := by have := Nat.lt_two_pow_self (n := n); omega
  have h2 : 2+n ≤ n*n := by nlinarith
  have h3 : n.choose 2 ≤ n*n := by rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have h4 : dimension n + 1 ≤ 2*(n*n) := by unfold dimension; omega
  calc
    _ ≤ (2 * 2^n) * (2 * 2^n)^dimension n := Nat.mul_le_mul_right _ h1
    _ = 2^((n+1)*(dimension n+1)) := by rw [pow_mul,pow_succ _ (dimension n),pow_succ]; ring
    _ ≤ 2^(4*n^3) := by
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.mul_le_mul (show n+1 ≤ 2*n by omega) h4).trans_eq (by ring)

/-- Theorem 7. The exceptional location is chosen before any repair
    map. On both domains the optimum is attained and its logarithm
    is bounded above and below by constant multiples of n cubed. -/
theorem continuousRetractions (I : Type) [Fintype I] [DecidableEq I] (hn : 5 ≤ Fintype.card I) :
    ∃ z : Finset I, z.card = 2 * Fintype.card I / 3 ∧
    ∃ Lfixed Lall : ℕ, IsLeast {L | achievable (fixed z) L} Lfixed ∧
      IsLeast {L | achievable (domain I) L} Lall ∧
      2^(Fintype.card I ^ 3 / 54) ≤ Lfixed ∧ Lfixed ≤ Lall ∧ Lall ≤ 2^(4 * Fintype.card I ^ 3) := by
  classical
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := 2 * Fintype.card I / 3)
    (by rw [card_univ]; omega)
  obtain ⟨L,hL,hb⟩ := upper I
  have ha : ∃ L, achievable (domain I) L := ⟨L,hL⟩
  have hf : ∃ L, achievable (fixed z) L := ⟨L,restrict_fixed z hL⟩
  refine ⟨z,hz,Nat.find hf,Nat.find ha,⟨Nat.find_spec hf,fun _ h => Nat.find_min' hf h⟩,
    ⟨Nat.find_spec ha,fun _ h => Nat.find_min' ha h⟩,?_,
    Nat.find_min' hf (restrict_fixed z (Nat.find_spec ha)),(Nat.find_min' ha hL).trans (hb.trans (upper_exponent _ hn))⟩
  exact (Nat.pow_le_pow_right (by decide) (lower_exponent _ _ hn hz)).trans (fixedLower z (Nat.find_spec hf))

#print axioms continuousRetractions
end SignedRepair.Cube
