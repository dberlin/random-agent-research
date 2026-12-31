module

public import DenseHCDescent

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] {p : Labels V I} {Q F : DGraph V}

theorem deficit_internal (pf : Partial F) (pq : Partial Q) (sub : Contains Q F)
    (internal : ∀ i j, Q i j → ¬ F i j → p.row i = p.col j) (S : I → Prop) :
    deficit p Q S = deficit p F S := by
  have eq : ∀ P : V → V → Prop, (∀ i j, P i j → p.row i ≠ p.col j) →
      tally Q P = tally F P := by
    intro P cross
    apply size_eq
    rintro ⟨i,j⟩
    exact ⟨fun e => ⟨Classical.byContradiction fun h => cross i j e.2 (internal i j e.1 h),e.2⟩,
      fun e => ⟨sub i j e.1,e.2⟩⟩
  rw [deficit_cut pq,deficit_cut pf,
    eq (fun i j => S (p.row i) ∧ ¬ S (p.col j)) (fun _ _ e h => e.2 (h ▸ e.1)),
    eq (fun i j => ¬ S (p.row i) ∧ S (p.col j)) (fun _ _ e h => e.1 (h.symm ▸ e.2))]

namespace Phase
variable {d : Phase V I} {C L : ℝ} {W : Flow V} {g q : I → I}

theorem Valid.balance (h : d.Valid Q) (base : Forest d.base)
    (bal : Balanced (d.child.map d.parent) d.base) : Balanced (d.child.map d.parent) Q := by
  apply (balanced_iff _ _).mpr
  intro i
  have old := (balanced_iff _ _).mp bal i
  exact (deficit_internal base.toPartial h.forest.toPartial h.old
    (fun a b e miss => ((h.allowed a b e).resolve_left miss).2.2.2.1) _).trans old

/-- No split on any edge of the parent relation implies the test on child
vertices is a pullback of a test on parent vertices, including unused labels. -/
theorem split_parent [Fintype I] {v : ℝ} (uniform : Flow.Uniform W C)
    (par : Components (Flow.above W p v) g)
    (gap : ∀ t, v < Flow.weight W p t → L ≤ Flow.weight W p t)
    (bal : Balanced (p.map g) Q) {S : I → Prop} (pos : 0 < deficit (p.map q) Q S) :
    L ≤ Flow.rect W (fun i => S (q (p.row i))) (fun j => ¬ S (q (p.col j))) ∨
    L ≤ Flow.rect W (fun i => ¬ S (q (p.row i))) (fun j => S (q (p.col j))) := by
  have witness : ∃ a b, Flow.above W p v a b ∧ ¬ (S (q a) ↔ S (q b)) := by
    by_contra hn
    have stable : ∀ a b, Flow.above W p v a b → (S (q a) ↔ S (q b)) :=
      fun a b he => Classical.byContradiction fun ne => hn ⟨a,b,he,ne⟩
    have eq : (fun a => S (q a)) = (fun a => S (q (g a))) := funext fun a =>
      propext (par.least _ stable _ _ (par.idem a).symm)
    rw [deficit_map,eq] at pos
    exact (ne_of_gt pos) (bal.zero (fun i => S (q i)))
  obtain ⟨a,b,edge,sep⟩ := witness
  have ne : a ≠ b := fun e => sep (by rw [e])
  have big := gap (a,b) edge
  simp only [Flow.weight,ite_eq_right ne] at big
  by_cases sa : S (q a)
  · have sb : ¬ S (q b) := fun sb => sep (iff_of_true sa sb)
    left
    refine big.trans (Flow.total_mono uniform.nonneg ?_)
    intro i j hij
    change S (q (p.row i)) ∧ ¬ S (q (p.col j))
    rw [show p.row i = a from hij.1,show p.col j = b from hij.2]
    exact ⟨sa,sb⟩
  · have sb : S (q b) := Classical.byContradiction fun hn => sep (iff_of_false sa hn)
    right
    refine big.trans (Flow.total_mono uniform.nonneg ?_)
    intro i j hij
    change ¬ S (q (p.row i)) ∧ S (q (p.col j))
    rw [show p.row i = a from hij.1,show p.col j = b from hij.2]
    exact ⟨sa,sb⟩

end Phase

omit [Fintype V] in
theorem Labels.map_comp (p : Labels V I) {q g : I → I} (h : ∀ i, g (q i) = g i) :
    (p.map q).map g = p.map g := by
  have eq : g ∘ q = g := funext h
  change p.map (g ∘ q) = _
  rw [eq]

end DenseHC.Factor
