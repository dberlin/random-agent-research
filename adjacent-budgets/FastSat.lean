module
public import FastSatState
public import UniversalWordCodec

@[expose] public section
namespace Adjacent.StackCode
open UniversalWord
namespace SatWord

variable {x z st : Fn} {k : Frames → ℕ}

private theorem fastCases (hx : Fast x) (f : Frames → Bits → Bits)
    (hd : Fast (fun r => f r []))
    (hc : ∀ b, Fast (fun r => f r (b :: (x r).tail))) : Fast (fun r => f r (x r)) := by
  apply transfer (hx.empty hd (hx.bit (hc true) (hc false)))
  intro r
  rcases x r with _|⟨_|_, xs⟩ <;> rfl

private theorem fastParse (hx : Fast x) (f : Frames → Option (ℕ × Bits) → Bits)
    (hd : Fast (fun r => f r none))
    (hs : ∀ {i : Frames → ℕ} {y : Fn}, NatFn i → Fast y →
      Fast (fun r => f r (some (i r, y r)))) :
    Fast (fun r => f r (Compute.unary (x r) 0)) := by
  have hw := fastScan hx
  apply transfer (hw.empty hd (hs ((NatFn.length hx).sub (NatFn.length hw)) hw.tail))
  intro r
  rw [parse_eq, Nat.zero_add]
  split <;> rfl

private theorem fastIndex (hz : Fast z) (hk : NatFn k) (f : Frames → Option Bool → Bits)
    (hd : Fast (fun r => f r none))
    (hs : ∀ {b : Frames → Bool}, Fast (fun r => [b r]) → Fast (fun r => f r (some (b r)))) :
    Fast (fun r => f r (z r)[k r]?) := by
  apply transfer ((hz.drop hk).empty hd (hs (hz.lookup hk)))
  intro r
  simp only [List.drop_eq_nil_iff]
  split
  · rename_i h; rw [List.getElem?_eq_none h]
  · rename_i h; rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge h)]; rfl

private theorem fastNext (hz : Fast z) (hx : Fast x) (hst : Fast st) :
    Fast (fun r => next (z r) (x r) (st r)) := by
  refine fastCases hx (fun r w => next (z r) w (st r)) (fastField (.const []) hst) ?_
  intro b
  refine fastCases hx.tail (fun r w => next (z r) (b :: w) (st r)) ?_ ?_
  · cases b <;> exact Fast.const (field [] [])
  intro op
  cases b
  · refine fastCases hst (fun r s => next (z r) (false :: op :: (x r).tail.tail) s)
      (.const (field [] [])) ?_
    intro a
    refine fastCases hst.tail (fun r s => next (z r) (false :: op :: (x r).tail.tail) (a :: s))
      (.const (field [] [])) ?_
    intro b
    exact fastField hx.tail.tail ((Fast.const [if op then a || b else a && b]).append hst.tail.tail)
  cases op
  · refine fastCases hst (fun r s => next (z r) (true :: false :: (x r).tail.tail) s)
      (.const (field [] [])) ?_
    intro a
    exact fastField hx.tail.tail ((Fast.const [!a]).append hst.tail)
  simp only [next]
  refine fastParse hx.tail.tail (fun r u => match u with
    | none => field [] []
    | some (i, ys) => match (z r)[i]? with
      | none => field [] []
      | some a => field ys (a :: st r)) (.const (field [] [])) ?_
  intro i ys hi hys
  refine fastIndex hz hi (fun r u => match u with
    | none => field [] []
    | some a => field (ys r) (a :: st r)) (.const (field [] [])) ?_
  intro a ha
  exact fastField hys (ha.append hst)

private theorem fastFinish (hx : Fast x) : Fast (fun r => [finish (x r)]) := by
  have hs := fastRest hx
  apply transfer ((fastFirst hx).empty (hs.tail.empty (hs.bit (.const [true]) (.const [false]))
    (.const [false])) (.const [false]))
  intro r
  unfold finish
  cases (rest (x r)).headD false <;> split_ifs <;> first | rfl | contradiction

/-- Delete exactly the zero padding before the first one. -/
private def trim (xs : Bits) := if xs.headD false then xs else xs.tail

private theorem trim_eq (xs : Bits) : trim^[xs.length] xs = xs.dropWhile (!·) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · rw [List.length_cons, Function.iterate_succ_apply]; exact ih
    · exact Function.iterate_fixed (f := trim) (x := true :: xs) rfl _

private theorem fastTrim (hx : Fast x) : Fast (fun r => (x r).dropWhile (!·)) := by
  have h (xs : Bits) (i : ℕ) : (trim^[i] xs).length ≤ xs.length := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', trim]
      split
      · exact ih
      · rw [List.length_tail]; omega
  obtain ⟨e, he⟩ := hx.bound
  have v := Fast.get 0
  apply transfer (Fast.loop hx hx (v.bit v v.tail) ⟨e, fun r i _ => (h (x r) i).trans (he r)⟩)
  exact fun r => trim_eq (x r)

private theorem fastReverse (hx : Fast x) : Fast (fun r => (x r).reverse) := by
  have h := NatFn.sub (NatFn.sub (NatFn.length hx.weaken) (NatFn.const 1))
    (NatFn.length (Fast.get 0))
  have g := hx.weaken.lookup h
  have n : NatFn (fun r => (x r).reverse.length) := by
    simp only [List.length_reverse]; exact NatFn.length hx
  apply transfer (Fast.tabulate (w := fun r => (x r).reverse.get) n g ?_)
  · exact fun r => List.ofFn_get _
  intro r i
  simp only [List.tail_cons, List.getElem?_cons_zero, Option.getD_some, unary,
    List.length_replicate, List.get_eq_getElem, List.getElem_reverse]
  have hi : i.val < (x r).length := lt_of_lt_of_eq i.isLt List.length_reverse
  rw [List.getElem?_eq_getElem (by omega)]; rfl

private theorem padding (xs : Bits) : xs.dropWhile (!·) = [] ↔ xs.all (!·) = true := by
  induction xs with
  | nil => simp
  | cons b xs ih => cases b <;> simp [ih]

end SatWord
open SatWord

/-- Arbitrary assignment, fuel, remaining stream and initial operand stack. -/
theorem Fast.evalPostfix {z x st : Fn} {t : Frames → ℕ}
    (hz : Fast z) (ht : NatFn t) (hx : Fast x) (hst : Fast st) :
    Fast (fun r => [Compute.evalPostfix (z r) (t r) (x r) (st r)]) := by
  have init := fastField hx hst
  obtain ⟨e, he⟩ := init.bound
  have body := fastNext hz.weaken (fastFirst (.get 0)) (fastRest (.get 0))
  have loop := Fast.loop ht init body ⟨e, fun r i _ =>
    (simulation (z r) (x r) (st r) i).1.trans (he r)⟩
  apply transfer (fastFinish loop)
  intro r
  change [finish ((SatWord.advance (z r))^[(unary (t r)).length] (field (x r) (st r)))] = _
  rw [unary, List.length_replicate, (SatWord.simulation (z r) (x r) (st r) (t r)).2]

/-- The packed checker uses the input length for both the witness width and
fuel. Short witnesses are zero-extended and long witnesses are truncated. -/
theorem Fast.satCheck {x y : Fn} (hx : Fast x) (hy : Fast y) :
    Fast (fun r => [Compute.satCheck (x r).length (x r).get (fun i => (y r)[i.val]?.getD false)]) := by
  let z := fun r => List.ofFn (fun i : Fin (x r).length => (y r)[i.val]?.getD false)
  have hz : Fast z := by
    refine Fast.tabulate (NatFn.length hx) (hy.weaken.lookup (NatFn.length (Fast.get 0))) ?_
    intro r i; simp [unary]
  have hf := fastReverse (fastTrim (fastReverse hx)).tail
  simp only [Compute.satCheck, List.ofFn_get, List.drop_one]
  refine fastParse hf (fun r u => [match u with
    | none => false
    | some (k, xs) => ((z r).drop k).all (!·) &&
        Compute.evalPostfix ((z r).take k) (x r).length xs []]) (.const [false]) ?_
  intro k xs hk hxs
  have ev := Fast.evalPostfix (hz.take hk) (NatFn.length hx) hxs (.const [])
  apply transfer ((fastTrim (hz.drop hk)).empty ev (.const [false]))
  intro r
  simp only [padding]
  cases ((z r).drop (k r)).all (!·) <;> rfl

#print axioms Fast.evalPostfix
#print axioms Fast.satCheck
end Adjacent.StackCode
