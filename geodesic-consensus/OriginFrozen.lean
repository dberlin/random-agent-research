module

public import OriginErasures

@[expose] public section

namespace GeodesicConsensus.Origins.Erasure
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [DecidableEq K] {i j : K}

private lemma origin_size {r n : ℕ} {H : Finset (Finset K)} {f : Finset K → Bool}
    {X Y : Finset K} (p : Path H f r X Y n) : X.card = r := by
  induction p with
  | edge h _ _ _ _ _ => exact h
  | join _ _ h _ => exact h

private lemma lift {I : Type} [DecidableEq I] {v : Finset I → Finset K} {H : Finset (Finset K)}
    {f : Finset K → Bool} (size : ∀ X, (v X).card = X.card + 1)
    (dist : ∀ X Y, (v X \ v Y).card = (X \ Y).card) (safe : ∀ X, v X ∉ H)
    {X Y : Finset I} {n : ℕ} (p : Path ∅ (f ∘ v) 7 X Y n) : Path H f 8 (v X) (v Y) n := by
  induction p with
  | edge hx hy _ _ step eq =>
    exact .edge (by rw [size,hx]) (by rw [size,hy]) (safe _) (safe _) (by rw [dist,step]) eq
  | join _ _ a b => exact a.join b

variable [Fintype K]

/-- Block every middle vertex except those with the prescribed ordered bits. -/
def outside (i j : K) := (slice K 8).filter fun X => i ∉ X ∨ j ∈ X

private lemma fixed_avoiding (size : Fintype.card K = 16) (ne : i ≠ j) (f : Finset K → Bool)
    (H : Finset (Finset K)) (allowed : ∀ X : Finset K, i ∈ X → j ∉ X → X ∉ H) :
    Seven H f := by
  let D := ({i,j} : Finset K)ᶜ
  have dim : Fintype.card ↥D = 14 := by
    rw [Fintype.card_coe]; unfold D; rw [card_compl,size,card_pair ne]
  let v := fun X : Finset ↥D => insert i (X.image Subtype.val)
  have fresh (X : Finset ↥D) {k : K} (hk : k ∈ ({i,j} : Finset K)) : k ∉ X.image Subtype.val := by
    intro mem
    obtain ⟨x,_,rfl⟩ := mem_image.mp mem
    exact mem_compl.mp x.property hk
  have wt (X : Finset ↥D) : (v X).card = X.card + 1 := by
    rw [show v X = insert i (X.image Subtype.val) from rfl,card_insert_of_notMem (fresh X (by simp)),
      card_image_of_injective _ Subtype.val_injective]
  have dist (X Y : Finset ↥D) : (v X \ v Y).card = (X \ Y).card := by
    have eq : v X \ v Y = X.image Subtype.val \ Y.image Subtype.val := by
      ext k
      by_cases h : k = i
      · subst k; simp [v,fresh X (show i ∈ ({i,j} : Finset K) by simp)]
      · simp [v,h]
    rw [eq,← image_sdiff _ _ Subtype.val_injective,card_image_of_injective _ Subtype.val_injective]
  have safe (X : Finset ↥D) : v X ∉ H := by
    apply allowed _ (mem_insert_self ..)
    exact fun h => (mem_insert.mp h).elim ne.symm (fresh X (by simp))
  obtain ⟨X,Y,d,p⟩ := fourteen (H := ∅) dim (by simp) (f ∘ v)
  have a := origin_size p
  refine ⟨v X,v Y,v Xᶜ,lift wt dist safe p,by rw [wt,card_compl,dim,a],safe _,?_,?_⟩
  · have eq : Y \ Xᶜ = X ∩ Y := by ext; simp [and_comm]
    rw [dist,eq]
    have count := card_sdiff_add_card_inter X Y
    omega
  · have eq : X \ Xᶜ = X := by ext; simp
    rw [dist,eq,a]

/-- The choice of the history can depend on the ordered pair. -/
theorem frozen (size : Fintype.card K = 16) (ne : i ≠ j) (f : Finset K → Bool) :
    Seven (outside i j) f := by
  apply fixed_avoiding size ne
  intro X hi hj h
  exact (mem_filter.mp h).2.elim (fun no => no hi) hj

def translates (A B : Finset K) :=
  let E := powersetCard 2 (A ∪ B)ᶜ
  E.image (fun U => A ∪ U) ∪ E.image (fun U => B ∪ U)

/-- One history avoids both six-site pole families, including the last vertex. -/
theorem poles (size : Fintype.card K = 16) {A B : Finset K} (a : A.card = 6) (b : B.card = 6)
    (dis : Disjoint A B) (f : Finset K → Bool) :
    (A ∪ B)ᶜ.card = 4 ∧ ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Seven (outside i j ∪ translates A B) f := by
  refine ⟨by rw [card_compl,size,card_union_of_disjoint dis,a,b],?_⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1 < A.card)
  refine ⟨i,hi,j,hj,ne,fixed_avoiding size ne f _ ?_⟩
  intro X yes no hit
  rcases mem_union.mp hit with outsideHit|pole
  · exact (mem_filter.mp outsideHit).2.elim (fun h => h yes) no
  rcases mem_union.mp pole with left|right
  · obtain ⟨U,_,rfl⟩ := mem_image.mp left
    exact no (mem_union_left _ hj)
  · obtain ⟨U,hU,rfl⟩ := mem_image.mp right
    rcases mem_union.mp yes with h|h
    · exact disjoint_left.mp dis hi h
    · exact mem_compl.mp ((mem_powersetCard.mp hU).1 h) (mem_union_left _ hi)

end
end GeodesicConsensus.Origins.Erasure
