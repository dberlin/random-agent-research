module
public import PathDecode

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

private theorem pair_bit {m n k : ℕ} (hn : n = 2^k) (u : Fin m) (v : Fin n) (i : ℕ) :
    (finProdFinEquiv (u,v)).val.testBit i =
      if i < k then v.val.testBit i else u.val.testBit (i-k) := by
  change (v.val + n * u.val).testBit i = _
  rw [Nat.add_comm, congrArg (· * u.val) hn, Nat.testBit_two_pow_mul_add _ (v.isLt.trans_eq hn)]

private theorem pack_width (N t : ℕ) : groups N * alphabet t = 2^(2*t+24+bits N) := by
  rw [groups, alphabet, ← pow_add, show bits N + 2*(t+12) = 2*t+24+bits N by omega]

theorem finish_lt {N : ℕ} (t : ℕ) (l : List ℕ) (j : Group N) (slot low : ℕ) (b : Bool) :
    finish t l j slot low b < 2^(2*t+24+bits N+weightBits (bits N) l) := by
  rw [pow_add, Nat.mul_comm, ← pack_width, ← weight_dyadic]
  unfold finish
  exact Fin.isLt _

/-- Each packed bit is a wire from one field, or zero above the address width. -/
theorem finish_bit {N : ℕ} (t : ℕ) (l : List ℕ) (j : Group N) (slot low : ℕ) (b : Bool) (i : ℕ) :
    (finish t l j slot low b).testBit i =
      if i < 2*t+23 then low.testBit i
      else if i = 2*t+23 then b
      else if i < 2*t+24+bits N then j.val.testBit (i-(2*t+24))
      else if i < 2*t+24+bits N+weightBits (bits N) l then slot.testBit (i-(2*t+24+bits N))
      else false := by
  have half : Fintype.card (Letter t) / 2 = 2^(2*t+23) := by
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _, alphabet,
      show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have full : alphabet t = 2^(2*t+24) := by rw [alphabet, show 2*(t+12) = 2*t+24 by omega]
  have cast_val {m n : ℕ} (h : m = n) (x : Fin n) : ((finCongr h).symm x).val = x.val := rfl
  unfold finish flatten halves
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm, pair_bit (pack_width N t),
    Prod.map, pair_bit full, cast_val, pair_bit half, Equiv.refl_apply, Equiv.prodPUnit_apply]
  by_cases h : i < 2*t+23
  · simp only [ite_eq_left (by omega : i < 2*t+24+bits N), ite_eq_left (by omega : i < 2*t+24),
      ite_eq_left h]
    change (low % (Fintype.card (Letter t) / 2)).testBit i = _
    rw [half, Nat.testBit_mod_two_pow]
    simp [h]
  simp only [ite_eq_right h]
  by_cases e : i = 2*t+23
  · rw [ite_eq_left (by omega : i < 2*t+24+bits N), ite_eq_left (by omega : i < 2*t+24),
      ite_eq_left e, e, Nat.sub_self]
    cases b <;> rfl
  rw [ite_eq_right e, ite_eq_right (by omega : ¬i < 2*t+24)]
  split
  · rfl
  · change (slot % weight (bits N) l).testBit (i-(2*t+24+bits N)) = _
    rw [weight_dyadic, Nat.testBit_mod_two_pow]
    split
    · simp [show i-(2*t+24+bits N) < weightBits (bits N) l by omega]
    · simp [show ¬i-(2*t+24+bits N) < weightBits (bits N) l by omega]

#check finish_bit
#print axioms finish_bit
#check finish_lt
#print axioms finish_lt
end PartialComposition.Secret.Linear.LocalRead
