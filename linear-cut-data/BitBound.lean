module
public import CutModel
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace LinearCutData

/-- The source coefficients alone give a lower bound within a logarithmic
    additive term of half the number of internal vertices. -/
theorem bit_bound {n : ℕ} (G : Network n) (B : ℕ)
    (bound : ∀ i, G.a i ≤ 2^B ∧ G.b i ≤ 2^B)
    (wins : ∀ x : Cut n, ∃ l m, Exposes G x l m) :
    n ≤ 2 * (B + Nat.log 2 n + 1) ∧ (20 ≤ n → n ≤ 4 * B) := by
  have h₁ : n * 2^B + 1 ≤ 2^(B + Nat.log 2 n + 1) := by
    rw [add_assoc, pow_add, mul_comm (2^B)]
    have p : 0 < (2:ℕ)^B := by positivity
    exact le_trans (by rw [add_mul,one_mul]; omega : n * 2^B + 1 ≤ (n+1)*2^B)
      (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  have h₂ : n ≤ 2 * (B + Nat.log 2 n + 1) := by
    have q := (integer_precision G B bound wins).trans (Nat.pow_le_pow_left h₁ 2)
    rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at q
    omega
  refine ⟨h₂,fun hn => ?_⟩
  have growth (k : ℕ) (hk : 5 ≤ k) : 4*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  by_cases small : Nat.log 2 n < 5
  · omega
  · have := (growth _ (le_of_not_gt small)).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    omega

#print axioms bit_bound
end LinearCutData
