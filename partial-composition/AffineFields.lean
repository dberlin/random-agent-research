module
public import PathAccess
public import RankParity

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

theorem readField_add (x y : ℕ → Bool) (a w : ℕ) :
    readField (fun i => x i ^^ y i) a w = (readField x a w ^^^ readField y a w) := by
  let pack (b : ℕ → Bool) : Fin (2^w) :=
    finFunctionFinEquiv (fun j : Fin w => finTwoEquiv.symm (b (a+j.val)))
  have unpack (b : ℕ → Bool) (j : Fin w) : word w (pack b) j = b (a+j.val) := by
    change (finFunctionFinEquiv.symm (pack b) j == 1) = _
    unfold pack
    rw [Equiv.symm_apply_apply]
    cases b (a+j.val) <;> rfl
  let z : Fin (2^w) := ⟨_, Nat.xor_lt_two_pow (pack x).isLt (pack y).isLt⟩
  change (pack (fun i => x i ^^ y i)).val = z.val
  apply congrArg Fin.val
  apply (word w).injective
  rw [word_add (pack x) (pack y) z rfl]
  funext j
  rw [unpack x j, unpack y j]
  exact unpack (fun i => x i ^^ y i) j

theorem extend_add {n : ℕ} (x y : Fin n → Bool) :
    extend (fun i => x i ^^ y i) = fun i => extend x i ^^ extend y i := by
  funext i
  by_cases h : i < n <;> simp [extend, h]

#check readField_add
#print axioms readField_add
#check extend_add
#print axioms extend_add
end PartialComposition.Secret.Linear.LocalRead
