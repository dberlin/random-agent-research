module

public import JointSystem
public import JointOuterPrice

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t q M H : ℕ} {V K J : Type} [Fintype V] [Field K] [Fintype J] [LinearOrder J]
  {T : Fin m → ℕ} {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}
  {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}
  {z : Fin m → V}

omit [Fintype V] in
private theorem no_bad (σ : Equiv.Perm (Fin m)) (d : Fin m)
    (small : d.val+2 ≤ #{a | idx a (z a) ≤ H}) :
    omitted idx (firstAxes σ (d.val+1)) H z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  let s := univ.filter fun j => idx (σ j) (z (σ j)) ≤ H
  have card : #s = #{a | idx a (z a) ≤ H} := card_equiv σ fun _ => by simp [s]
  have sub : s ⊆ Iic d := by
    intro j hj
    apply mem_Iic.mpr
    by_contra! lt
    let a : {a // a ∉ firstAxes σ (d.val+1)} := ⟨σ j,by simp [mem_firstAxes,lt.not_ge]⟩
    have high := w.property a
    change w.val = fun i : {a // a ∉ firstAxes σ (d.val+1)} => z i.val at hw
    rw [hw] at high
    exact high.not_ge (mem_filter.mp hj).2
  have low := card_le_card sub
  rw [card, Fin.card_Iic] at low
  omega

private theorem cut_pos (I : Finset (Fin m)) (x : Fin m → V) (ne : f x ≠ 0) :
    0 < (fullCut f I).rank := by
  let A := fullCut f I
  by_contra! h
  have zero : A.rank = 0 := Nat.eq_zero_of_le_zero h
  rw [Matrix.rank_eq_finrank_span_cols] at zero
  have mem : A.col x ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span ⟨x,rfl⟩
  rw [Submodule.finrank_eq_zero.mp zero, Submodule.mem_bot] at mem
  have hit : A x x = 0 := congrFun mem x
  exact ne (by simpa [A, fullCut] using hit)

/-- Once the first `d+1` widths hold, no upper tuple can remain beyond the
next cutoff. The designated column is absent, not just of rank at most one. -/
theorem exclude_tail (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (kill : KillsProper G f) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e)
    (mono : Monotone T) (pack : Packed T idx f) (σ : Equiv.Perm (Fin m)) (d : Fin m)
    (more : d.val+1 < m) (le : T d ≤ height q M d.val)
    (prev : ∀ a b, CutAt T idx f d.val a b → min a b ≤ limit q M d.val)
    (small : d.val+2 ≤ #{a | idx a (z a) ≤ height q M d.val})
    (x : Fin m → V) (ne : f x ≠ 0)
    (tail : ∀ a ∉ firstAxes σ (d.val+1), height q M d.val < idx a (x a)) : False := by
  let I := firstAxes σ (d.val+1)
  let H := height q M d.val
  let L := limit q M d.val
  let g := upperPart idx f I H
  let w := (fullCut g I).rank
  have pos : 0 < L := limit_pos hq hM _
  have hp : 0 < H := by unfold H height; exact Nat.mul_pos (by positivity) pos
  have hw : 0 < w := cut_pos I x (by rwa [show g x = f x from ite_eq_left tail])
  have out : ∃ a, a ∉ I := ⟨_,notMem_firstAxes σ ⟨d.val+1,more⟩⟩
  have upper : High idx I H := ⟨fun a => x a.val,fun a => tail _ a.property⟩
  obtain ⟨p⟩ := initial_exists gap out upper
  obtain ⟨tests,bad⟩ := system_tests p (x d) size out kill down supp
  have loss : Fintype.card ↥tests.bad ≤ 0 := by
    rw [bad, no_bad σ d small]
    simp
  have charge : H * w ≤ q * (M * (L * w)) := by
    refine tests.charge_loss hp loss ?_
    intro S sub
    have bill := outer_price mono pack count σ d le L prev S sub
    change (fullCut g S).rank ≤ M * (L * max w 1) at bill
    rw [max_eq_left hw] at bill
    exact bill
  change 4 * q * M * L * w ≤ q * (M * (L * w)) at charge
  simp only [mul_assoc] at charge
  have positive : 0 < q * (M * (L * w)) := by positivity
  omega

#check exclude_tail
#print axioms exclude_tail
end SliceCore.Block.Joint
