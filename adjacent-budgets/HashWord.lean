module
public import HashWordOps
public import UniversalWord

@[expose] public section
namespace Adjacent.StackCode
open Layout HashWord

variable {x : Fn} {a s j : Frames → ℕ}

private theorem fastLabel (hx : Fast x) (ha : NatFn a) (hs : NatFn s) :
    NatFn (fun r => label (x r) (a r) (s r)) :=
  NatFn.choose (hx.slice ha hs.clog) hs

private theorem universalList {n} (p k : ℕ) (w : Word n) :
    List.ofFn (Machine.universal (List.ofFn w).length p k (List.ofFn w).get) =
      List.ofFn (Machine.universal n p k w) := by
  generalize h : List.ofFn w = y
  have he : y.length = n := by rw [← h,List.length_ofFn]
  subst n
  have e : w = y.get := List.ofFn_injective (h.trans (List.ofFn_get y).symm)
  rw [e]

private theorem fastValue (hx : Fast x) (ha : NatFn a) (hs : NatFn s) :
    Fast (fun r => List.ofFn (value (x r) (a r) (s r))) := by
  have hp := (fastLabel hx ha hs).add (NatFn.const 1)
  have hn := (fastLabel hx (ha.add hs.clog) hs).add (NatFn.const 1)
  simpa only [universalList,value] using (hx.slice (ha.add hs.hashField) hs).universal hp hn

private theorem fastBranch {p q : Frames → Bool} (hj : NatFn j) (ha : NatFn a)
    (hp : Fast (fun r => [p r])) (hq : Fast (fun r => [q r])) :
    Fast (fun r => [if j r < a r then p r else q r]) := by
  have h := Fast.empty (ha.sub hj) hq hp
  simpa only [unary,List.replicate_eq_nil_iff,Nat.sub_eq_zero_iff_le,← not_lt,ite_not,
    apply_ite (fun b => [b])] using h

private theorem fastTag (hx : Fast x) (ha : NatFn a) (hs : NatFn s) (hj : NatFn j) :
    Fast (fun r => [tagBit (x r) (a r) (s r) (j r)]) := by
  have hl := fastLabel hx (ha.add ((NatFn.const 2).mul hs.clog)) (hs.hashHeight.add (NatFn.const 1))
  have hA := ha.add hs.hashPrefix
  have hB := hA.add (hs.hashHeight.mul hs)
  have h₁ := (hx.slice (hA.add (hs.mul hj)) hs).hashBit (hx.slice (ha.add hs.hashField) hs)
  have h₂ := (hx.slice (hB.add (hs.mul (hj.sub hl))) hs).hashBit (fastValue hx ha hs)
  exact fastBranch hj hl h₁ h₂

private theorem fastBlock (hx : Fast x) (ha : NatFn a) (hs : NatFn s) :
    Fast (fun r => block (x r) (a r) (s r)) := by
  refine Fast.append (hx.slice ha hs.hashField) ?_
  refine Fast.tabulate hs.hashHeight (fastTag hx.weaken ha.weaken hs.weaken
    (NatFn.length (Fast.get 0))) ?_
  intro r i
  simp only [List.tail_cons,List.getElem?_cons_zero,Option.getD_some,unary,List.length_replicate]

/-- A single word program for all sizes and all seed stacks. The outer
emitter enumerates product coordinates, and its body emits a field and
the matrix rows of the target without introducing any advice. -/
theorem Fast.productMap : Fast (fun r => List.ofFn
    (Hash.productMap Machine.universal (r[0]?.getD []).length
      (fun i => (r[1]?.getD [])[i.val]?.getD false))) := by
  have hs := NatFn.length (Fast.get 0)
  have hi := NatFn.length (Fast.get 0)
  have h := Fast.emit hs.hashBlocks (fastBlock (Fast.get 1).weaken
    (hs.hashSeed.weaken.mul hi) hs.weaken)
  simpa only [product_list,unary,List.length_replicate,List.getElem?_cons_zero,
    Option.getD_some,List.tail_cons] using h

#print axioms Fast.productMap
end Adjacent.StackCode
