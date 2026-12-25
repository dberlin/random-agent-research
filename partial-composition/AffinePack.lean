module
public import PathAccess

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

private theorem digit_affine {n k : ℕ} [NeZero n] (hn : n = 2^k) (a b c : ℕ) :
    (Fin.ofNat n (a ^^^ b ^^^ c)).val =
      (Fin.ofNat n a).val ^^^ (Fin.ofNat n b).val ^^^ (Fin.ofNat n c).val := by
  change (a ^^^ b ^^^ c) % n = a % n ^^^ b % n ^^^ c % n
  rw [hn]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

private theorem prod_affine {m n k : ℕ} (hn : n = 2^k)
    {d a b c : Fin m} {w x y z : Fin n}
    (hi : d.val = a.val ^^^ b.val ^^^ c.val) (lo : w.val = x.val ^^^ y.val ^^^ z.val) :
    (finProdFinEquiv (d,w)).val = (finProdFinEquiv (a,x)).val ^^^
      (finProdFinEquiv (b,y)).val ^^^ (finProdFinEquiv (c,z)).val := by
  have bit (u : Fin m) (v : Fin n) (i : ℕ) :
      (finProdFinEquiv (u,v)).val.testBit i =
        if i < k then v.val.testBit i else u.val.testBit (i-k) := by
    change (v.val + n * u.val).testBit i = _
    rw [Nat.add_comm, congrArg (· * u.val) hn, Nat.testBit_two_pow_mul_add _ (v.isLt.trans_eq hn)]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, bit, hi, lo]
  split <;> rfl

theorem finish_affine {N : ℕ} (t : ℕ) (l : List ℕ) (j : Group N)
    (a b c x y z : ℕ) (p q r : Bool) :
    finish t l j (a ^^^ b ^^^ c) (x ^^^ y ^^^ z) (p ^^ q ^^ r) =
      (finish t l j a x p ^^^ finish t l j b y q ^^^ finish t l j c z r) := by
  have half : Fintype.card (Letter t) / 2 = 2^(2*t+23) := by
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _, alphabet,
      show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have width : groups N * alphabet t = 2^(bits N + 2*(t+12)) := (pow_add _ _ _).symm
  let : NeZero (weight (bits N) l) := ⟨by rw [weight_dyadic]; positivity⟩
  let : NeZero (Fintype.card (Letter t) / 2) := ⟨by rw [half]; positivity⟩
  have cast_val {m n : ℕ} (h : m = n) (i : Fin n) : ((finCongr h).symm i).val = i.val := rfl
  unfold finish flatten halves
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm]
  apply prod_affine width
  · exact digit_affine (weight_dyadic _ _) a b c
  apply prod_affine (show alphabet t = 2^(2*(t+12)) from rfl)
  · simp
  simp only [cast_val]
  apply prod_affine half
  · cases p <;> cases q <;> cases r <;> rfl
  · exact digit_affine half x y z

#check finish_affine
#print axioms finish_affine
end PartialComposition.Secret.Linear.LocalRead
