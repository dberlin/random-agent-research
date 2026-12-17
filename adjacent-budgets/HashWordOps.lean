module
public import HashWordBits
public import HashWordLayout
public import HashWordDecode
public import FastArithmetic

@[expose] public section
namespace Adjacent.StackCode
open Layout HashWord

variable {a n : Frames → ℕ}

theorem Fast.slice {x : Fn} (hx : Fast x) (ha : NatFn a) (hn : NatFn n) :
    Fast (fun r => List.ofFn (HashWord.slice (x r) (a r) (n r))) := by
  refine Fast.tabulate hn (hx.weaken.lookup (ha.weaken.add (NatFn.length (Fast.get 0)))) ?_
  intro r i
  simp [HashWord.slice,unary]

private theorem lookupNat {x : Fn} (hx : Fast x) (ha : NatFn a) :
    NatFn (fun r => ((x r)[a r]?.getD false).toNat) := by
  have h := (hx.lookup ha).bit (NatFn.const 1) (NatFn.const 0)
  suffices e : (fun r => if [(x r)[a r]?.getD false].headD false then unary 1 else unary 0) =
      (fun r => unary ((x r)[a r]?.getD false).toNat) by unfold NatFn; rw [← e]; exact h
  funext r
  cases (x r)[a r]?.getD false <;> rfl

private theorem stepNat {x : Fn} (hx : Fast x) (hn : NatFn n) (ha : NatFn a) :
    NatFn (fun r => step (x r) (n r) (a r)) :=
  (ha.unpair₁.add (NatFn.const 1)).pair
    ((((NatFn.const 2).mul ha.unpair₂).add (lookupNat hx ha.unpair₁)).mod hn)

private theorem stepUnary (x : Bits) (n i : ℕ) :
    (fun w : Bits => unary (step x n w.length))^[i] (unary 0) = unary ((step x n)^[i] 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (step x n)]
    simp only [unary,List.length_replicate]

/-- Decode a label by Horner iteration, pairing the index with the residue. -/
theorem NatFn.choose {m : Frames → ℕ} {x : ∀ r, Word (Nat.clog 2 (m r))}
    (hx : Fast (fun r => List.ofFn (x r))) (hm : NatFn m) :
    NatFn (fun r => Hash.choose (x r) (m r)) := by
  obtain ⟨d,hd⟩ := NatFn.bound (hm.clog.pair hm)
  have hs := stepNat hx.weaken hm.weaken (NatFn.length (Fast.get 0))
  have h := Fast.loop hm.clog (NatFn.const 0) hs (by
    refine ⟨d,fun r i hi => ?_⟩
    change ((fun w : Bits => unary (step (List.ofFn (x r)) (m r) w.length))^[i] (unary 0)).length ≤ _
    rw [stepUnary,unary,List.length_replicate]
    exact (decode_bound (x r) i (by simpa only [unary,List.length_replicate] using hi)).trans (hd r))
  change Fast (fun r => (fun w : Bits => unary (step (List.ofFn (x r)) (m r) w.length))^[
    (unary (Nat.clog 2 (m r))).length] (unary 0)) at h
  simp_rw [show ∀ i, (unary i).length = i from fun _ => List.length_replicate,stepUnary] at h
  simpa only [show ∀ i, (unary i).length = i from fun _ => List.length_replicate,decoded]
    using (NatFn.length h).unpair₂

private theorem parity {n : Frames → ℕ} (hn : NatFn n) :
    Fast (fun r => [decide (n r % 2 = 1)]) := by
  have h := Fast.empty (hn.mod (NatFn.const 2)) (Fast.const [false]) (Fast.const [true])
  suffices e : (fun r => if unary (n r % 2) = [] then [false] else [true]) =
      (fun r => [decide (n r % 2 = 1)]) by rw [← e]; exact h
  funext r
  rcases (show n r % 2 = 0 ∨ n r % 2 = 1 by omega) with he|he <;> rw [he] <;> rfl

private theorem dotSum {k : ℕ} (x y : Word k) :
    (∑ i, (x i && y i).toNat) = ∑ i ∈ Finset.range k,
      ((List.ofFn x)[i]?.getD false).toNat * ((List.ofFn y)[i]?.getD false).toNat := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
  cases x i <;> cases y i <;> rfl

theorem Fast.hashBit {x y : ∀ r, Word (n r)}
    (hx : Fast (fun r => List.ofFn (x r))) (hy : Fast (fun r => List.ofFn (y r))) :
    Fast (fun r => [Hash.hashBit (x r) (y r)]) := by
  have hi := NatFn.length (Fast.get 0)
  have h := parity ((NatFn.length hx).sum ((lookupNat hx.weaken hi).mul (lookupNat hy.weaken hi)))
  simpa only [Hash.hashBit,dotSum,List.length_ofFn,List.tail_cons,List.getElem?_cons_zero,
    Option.getD_some,unary,List.length_replicate] using h

namespace NatFn

theorem hashHeight (hn : NatFn n) : NatFn (fun r => height (n r)) :=
  hn.add (((const 64).mul (hn.add (const 2))).clog)

theorem hashPrefix (hn : NatFn n) : NatFn (fun r => Hash.prefixWidth (n r)) :=
  ((const 2).mul hn.clog).add (hn.hashHeight.add (const 1)).clog

theorem hashField (hn : NatFn n) : NatFn (fun r => Hash.fieldWidth (n r)) :=
  hn.hashPrefix.add ((hn.hashHeight.mul hn).add (hn.hashHeight.mul hn))

theorem hashSeed (hn : NatFn n) : NatFn (fun r => Hash.seedWidth (n r)) :=
  hn.hashField.add hn

theorem hashBlocks (hn : NatFn n) : NatFn (fun r => n r ^ 9) := by
  have h (k : ℕ) : NatFn (fun r => n r ^ k) := by
    induction k with
    | zero => simp only [pow_zero]; exact const 1
    | succ k ih => simp only [pow_succ]; exact ih.mul hn
  exact h 9

theorem inputBits (hn : NatFn n) : NatFn (fun r => Hash.inputBits (n r)) :=
  hn.hashBlocks.mul hn.hashSeed

theorem outputBits (hn : NatFn n) : NatFn (fun r => Hash.outputBits (n r)) :=
  hn.hashBlocks.mul (hn.hashPrefix.add (hn.hashHeight.mul (((const 2).mul hn).add (const 1))))

end NatFn

#print axioms NatFn.choose
#print axioms Fast.hashBit
#print axioms Fast.slice
#print axioms NatFn.inputBits
#print axioms NatFn.outputBits
end Adjacent.StackCode
