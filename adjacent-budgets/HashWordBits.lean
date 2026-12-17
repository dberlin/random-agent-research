module
public import FastTools

@[expose] public section
namespace Adjacent.StackCode

variable {f : Fn} {k : Frames → ℕ}

theorem Fast.drop (hf : Fast f) (hk : NatFn k) : Fast (fun r => (f r).drop (k r)) := by
  obtain ⟨e,he⟩ := hf.bound
  have h := Fast.loop hk hf ((Fast.get 0).tail) (by
    refine ⟨e,fun r i _ => ?_⟩
    change (List.tail^[i] (f r)).length ≤ _
    rw [List.tail_iterate,List.length_drop]
    exact (Nat.sub_le ..).trans (he r))
  change Fast (fun r => List.tail^[(unary (k r)).length] (f r)) at h
  simpa only [unary,List.length_replicate,List.tail_iterate] using h

theorem Fast.lookup (hf : Fast f) (hk : NatFn k) :
    Fast (fun r => [(f r)[k r]?.getD false]) := by
  have h := (hf.drop hk).bit (Fast.const [true]) (Fast.const [false])
  suffices e : (fun r => if ((f r).drop (k r)).headD false then [true] else [false]) =
      (fun r => [(f r)[k r]?.getD false]) by rw [← e]; exact h
  funext r
  rw [List.headD_eq_head?_getD,List.head?_drop]
  cases (f r)[k r]?.getD false <;> rfl

/-- Emit one bit for each zero-based index. Only in-range values of the
body have to agree with the intended word. -/
theorem Fast.tabulate {g : Frames → Bool} {w : ∀ r, Fin (k r) → Bool}
    (hk : NatFn k) (hg : Fast (fun r => [g r]))
    (he : ∀ r (i : Fin (k r)), g (unary i.val :: r) = w r i) :
    Fast (fun r => List.ofFn (w r)) := by
  have h := Fast.emit hk hg
  have eq (a : Frames) (n : ℕ) :
      (List.range n).flatMap (fun i => [g (unary i :: a)]) =
      (List.range n).map (fun i => g (unary i :: a)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,List.map_append]; rfl
  suffices e : (fun r => (List.range (unary (k r)).length).flatMap
      (fun i => [g (unary i :: r)])) = (fun r => List.ofFn (w r)) by rw [← e]; exact h
  funext r
  rw [eq,unary,List.length_replicate]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact he r ⟨i,by simpa using hj⟩

theorem Fast.take (hf : Fast f) (hk : NatFn k) : Fast (fun r => (f r).take (k r)) := by
  let n := fun r => min (k r) (f r).length
  let w := fun r (i : Fin (n r)) => (f r)[i.val]?.getD false
  have h : Fast (fun r => List.ofFn (w r)) := by
    refine Fast.tabulate (hk.min (NatFn.length hf))
      (hf.weaken.lookup (NatFn.length (Fast.get 0))) ?_
    intro r i
    simp [w,unary]
  suffices e : (fun r => List.ofFn (w r)) = (fun r => (f r).take (k r)) by rw [← e]; exact h
  funext r
  apply List.ext_getElem
  · simp [n]
  intro i hi hj
  have lt : i < (f r).length := (List.length_take ▸ hj : i < min (k r) (f r).length) |>.trans_le
    (min_le_right ..)
  simp only [List.getElem_ofFn,w,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_take]

theorem Fast.zeros (hk : NatFn k) : Fast (fun r => List.replicate (k r) false) := by
  have h := Fast.emit hk (Fast.const [false])
  have eq (n : ℕ) : (List.range n).flatMap (fun _ => [false]) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ']; rfl
  simpa only [unary,List.length_replicate,eq] using h

#print axioms Fast.take
#print axioms Fast.zeros
end Adjacent.StackCode
