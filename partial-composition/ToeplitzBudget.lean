module

public import ToeplitzClock

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
open Seed (range_bound)
variable {n M m w : ℕ}

lemma small (M : ℕ) : levels M ≤ 2*M :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self : 2*M < 2^(2*M)).le

/-- All indices are charged words. This bounds even the largest mask
    counter including its endpoint, the flattened input and row ends,
    and the index of the last possible seed literal. The clock itself
    is an observation and is never used as an address. -/
theorem storage (n M w : ℕ) :
    2^(2*bits M) < 2^wordSize n M w ∧
    (M+1)*(w+1) < 2^wordSize n M w ∧
    n+width (bits M)+1 < 2^wordSize n M w := by
  rw [bits_eq,five]
  have l := small M
  unfold wordSize
  refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),?_,?_⟩
  · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_two_pow_self : M+1 < 2^(M+1))
      (Nat.lt_two_pow_self : w+1 < 2^(w+1)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (show n+5*levels M+1 ≤ 32*(n+M+w+1) by omega).trans_lt Nat.lt_two_pow_self

lemma ticket_mono (n M w : ℕ) {i j : ℕ} (le : i ≤ j) : ticket n M w i ≤ ticket n M w j := by
  unfold ticket operations
  rw [five,five]
  gcongr

/-- Polynomial in the original arity, number of input occurrences and
    maximum source-record length, with no logarithm or seed oracle. -/
def budget (n M w : ℕ) :=
  setup M * slot n M w + (2*M)*(4*M)^4*M * ticket n M w (2*M)

theorem polynomial (F : Bank n M) (hM : 0 < M) (hw : ∀ i : Fin M, F[i.val].length ≤ w) :
    clock F w ≤ budget n M w := by
  refine (bill_bound F hw (show M ≤ 2^bits M by rw [bits_eq]; exact fit M)).trans ?_
  rw [bits_eq,budget]
  have l := small M
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right M
    (Nat.mul_le_mul l (Nat.pow_le_pow_left (range_bound M hM) _))) (ticket_mono _ _ _ l)) _

end PartialComposition.Isolation.Toeplitz
