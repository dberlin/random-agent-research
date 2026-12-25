module
public import LinearGreedy

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

/-- Binary words in numerical order, with the least significant bit first. -/
def word (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) := Greedy.binary (Equiv.refl _)

/-- Sign convention: positive signs encode zero bits. -/
def signs (m : ℕ) : Fin (2^m) ≃ (Fin m → Bool) :=
  (word m).trans (Equiv.arrowCongr (Equiv.refl _) ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)

variable {M T S : Type} [Fintype T]

def parity (H : T → M → Bool) (b : T → Bool) (j : M) : Bool :=
  decide (Even #{i | b i = true ∧ H i j = false})

def readBits (l : S ≃ (M → Bool)) (H : T → M → Bool) (b : T → Bool) : S :=
  l.symm (parity H b)

theorem parity_sign (H : T → M → Bool) (b : T → Bool) (j : M) :
    sgn (parity H b j) = ∏ i, if b i then sgn (H i j) else 1 := by
  have e (i : T) : (if b i then sgn (H i j) else 1) =
      if b i = true ∧ H i j = false then (-1 : ℝ) else 1 := by
    cases b i <;> cases H i j <;> simp [sgn]
  simp_rw [e]
  rw [← prod_filter, prod_const]
  rcases Nat.even_or_odd #{i | b i = true ∧ H i j = false} with h | h
  · simp [parity, sgn, h, h.neg_one_pow]
  · simp [parity, sgn, Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

#check readBits
#print axioms readBits
#check parity_sign
#print axioms parity_sign
end PartialComposition.Secret.Linear
