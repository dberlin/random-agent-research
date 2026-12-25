module
public import AuxiliaryPencilRun
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I K R F : Type} [Fintype I] [Fintype K] [Field F] {X : I → Type}
    {A C : Finset I} {c : K → Cut I} {r b : ℕ}

/-- The singleton survivor gives the desired hyperplane, with the free block
of the packed equations now serving as the fixed contraction block. -/
theorem finish (P : Frame X A C c Unit R F) (e : Fin r ≃ R) :
    Auxiliary X A (A \ C) F (fun k => c ((Fintype.equivFin K).symm k)) r := by
  let num := Fintype.equivFin K
  let g := fun k => P.g (num.symm k)
  refine ⟨g,P.φ (),fun i => P.w (e i),fun j => P.v () (e j),fun _ => P.fixed _,?_,?_,
    fun _ => P.dw _,?_,?_⟩
  · intro u du
    let v := fun k => u (num k)
    have dv : Free c v := by
      intro k
      simpa only [num,Equiv.symm_apply_apply] using du (num k)
    have eq : eval g u = eval P.g v := by
      funext x
      exact Fintype.sum_equiv num.symm _ _ fun k => by simp [g,v]
    rw [eq,P.kill _ _ dv]
  · intro f df zero
    obtain ⟨u,du,eq⟩ := P.cover f df (by rintro ⟨⟩; exact zero)
    refine ⟨fun k => u (num.symm k),fun k => du _,?_⟩
    rw [eq]
    funext x
    exact Fintype.sum_equiv num _ _ fun k => by simp [g]
  · intro j x y same
    exact P.dv () (e j) x y fun i hi => same i (mem_sdiff.mpr
      ⟨P.sub hi,fun h => (mem_sdiff.mp h).2 hi⟩)
  · intro i j
    have dep : Dep (univ \ C) (P.w (e i)) := fun x y h => P.dw _ x y fun m hm =>
      h m (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hm).2⟩)
    simp only [mul_comm (P.w (e i) _) _,P.read () () (e j) _ dep,ite_true,P.dual,
      e.injective.eq_iff]

theorem Run.auxiliary [∀ i, Fintype (X i)] (p : Run X A Unit r b) (hr : 2 ≤ r) :
    ∃ (J : Finset I) (l : ℕ) (cuts : Fin l → Cut I),
      l ≤ b ∧ J ⊆ A ∧ J.Nonempty ∧ (A \ J).Nonempty ∧
      (∏ i ∈ J, Fintype.card (X i)) = r ∧ (∀ k, (cuts k).fixed ⊆ A) ∧
      ∀ (F : Type) [Field F], Auxiliary X A J F cuts r := by
  obtain ⟨K,R,fK,fR,C,c,⟨i,hi⟩,sub,prod,fee,rank,early,fam⟩ := p
  refine ⟨A \ C,Fintype.card K,fun k => c ((Fintype.equivFin K).symm k),fee,sdiff_subset,?_,
    ⟨i,mem_sdiff.mpr ⟨sub hi,fun h => (mem_sdiff.mp h).2 hi⟩⟩,prod,fun _ => early _,?_⟩
  · by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,prod_empty] at prod
    omega
  · intro F inst
    obtain ⟨P⟩ := fam F
    exact finish P (Fintype.equivFinOfCardEq rank).symm

#check Run.auxiliary
#print axioms Run.auxiliary
end SliceCore.Block.Joint.TwoList.AuxPencil
