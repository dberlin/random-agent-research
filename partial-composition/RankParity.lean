module
public import LinearDirectory

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

/-- Coordinate zero is the least significant bit. -/
theorem word_bit {k : ℕ} (x : Fin (2^k)) (i : Fin k) :
    word k x i = x.val.testBit i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (finFunctionFinEquiv.symm x i == 1) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff]
  rfl

theorem word_add {k : ℕ} (x y z : Fin (2^k)) (h : z.val = x.val ^^^ y.val) :
    word k z = fun i => word k x i ^^ word k y i := by
  funext i
  rw [word_bit, word_bit, word_bit, h, Nat.testBit_xor]

private theorem readBits_add {T : Type} [Fintype T] {m : ℕ} (H : T → Fin m → Bool)
    (a b : T → Bool) :
    word m (readBits (signs m) H (fun i => a i ^^ b i)) =
      fun j => word m (readBits (signs m) H a) j ^^ word m (readBits (signs m) H b) j := by
  funext j
  have hs (w : T → Bool) : sgn (!(word m (readBits (signs m) H w) j)) =
      ∏ i, if w i then sgn (H i j) else 1 := by
    change sgn (signs m ((signs m).symm (parity H w)) j) = _
    rw [Equiv.apply_symm_apply, parity_sign]
  have mul (x y z : Bool) (h : sgn (!z) = sgn (!x) * sgn (!y)) : z = (x ^^ y) := by
    cases x <;> cases y <;> cases z <;> first | rfl | norm_num [sgn] at h
  apply mul
  rw [hs, hs, hs, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases H i j <;> simp [sgn]

theorem reader_add (N : ℕ) (a b : Group N → Bool) :
    (reader N (fun i => a i ^^ b i)).val = (reader N a).val ^^^ (reader N b).val := by
  let z : Label N := ⟨_, Nat.xor_lt_two_pow (reader N a).isLt (reader N b).isLt⟩
  change _ = z.val
  apply congrArg Fin.val
  apply (word (labels N)).injective
  rw [word_add (reader N a) (reader N b) z rfl]
  exact readBits_add (greedyColumns (Equiv.refl _) (groups N)) a b

#check word_bit
#print axioms word_bit
#check word_add
#print axioms word_add
#check reader_add
#print axioms reader_add
end PartialComposition.Secret.Linear
