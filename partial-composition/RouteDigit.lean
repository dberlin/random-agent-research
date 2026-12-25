module
public import SignalFixed

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset LocalRead

private def shiftField {n k : ℕ} [NeZero n] (h : n = 2^k) (r s : ℕ) : Equiv.Perm (Fin n) :=
  let f (i : Fin n) := Fin.ofNat n (i.val ^^^ r ^^^ s)
  have inv : Function.Involutive f := by
    intro i
    apply Fin.ext
    change (((i.val ^^^ r ^^^ s) % n ^^^ r ^^^ s) % n) = i.val
    subst n
    rw [Nat.xor_assoc i.val, Nat.xor_assoc _ r s, Nat.xor_mod_two_pow,
      Nat.mod_mod, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt i.isLt, Nat.xor_assoc,
      Nat.xor_self, Nat.xor_zero]
  ⟨f, f, inv, inv⟩

/-- Translate the shared pattern index and each independent within-half index.
    The same permutation works for every parent address and slot. -/
theorem translate_digit {N t : ℕ} (v : Valid N) (r s : ℕ) (a b : Group N → ℕ) :
    ∃ e : Equiv.Perm (Digit N t), ∀ (l : List ℕ) (j : Group N) (x y z u : ℕ) (d : Digit N t),
      assemble v t l j (x ^^^ y ^^^ z) u (e d).1.val ((e d).2 j).val =
        assemble v t l j x u d.1.val (d.2 j).val ^^^ assemble v t l j y 0 r (a j) ^^^
          assemble v t l j z 0 s (b j) := by
  have half : Fintype.card (Letter t) / 2 = 2^(2*t+23) := by
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _, alphabet,
      show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  let : NeZero (Fintype.card (Letter t) / 2) := ⟨by rw [half]; positivity⟩
  refine ⟨Equiv.prodCongr (shiftField (k := groups N - labels N) rfl r s)
    (Equiv.piCongrRight fun j => shiftField half (a j) (b j)), ?_⟩
  intro l j x y z u d
  change assemble v t l j (x ^^^ y ^^^ z) u
    (Fin.ofNat (2^(groups N - labels N)) (d.1.val ^^^ r ^^^ s)).val
    (Fin.ofNat (Fintype.card (Letter t) / 2) ((d.2 j).val ^^^ a j ^^^ b j)).val = _
  calc
    _ = assemble v t l j (x ^^^ y ^^^ z) (u ^^^ 0 ^^^ 0)
        (d.1.val ^^^ r ^^^ s) ((d.2 j).val ^^^ a j ^^^ b j) := by
      simp only [assemble, halfBit, finish, Fin.ofNat_val_eq_self, Nat.xor_zero]
    _ = _ := by simp only [assemble, half_add, finish_affine]

#check translate_digit
#print axioms translate_digit
end PartialComposition.Secret.Linear.Signal
