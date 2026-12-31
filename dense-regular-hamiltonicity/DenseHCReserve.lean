module

public import DenseHCProtect

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] [Fintype I] {J F G : DGraph V} {p : Labels V I}
  {g : I → I} {B Z : Finset V}

/-- The endpoints of every new one-edge path were singleton paths in J. -/
def ProtectedLink (p : Labels V I) (J F : DGraph V) (Z : Finset V) (t : I × I) : Prop :=
  ∃ x y, x ∈ Z ∧ y ∈ Z ∧ Isolate J x ∧ Isolate J y ∧ F x y ∧ StartCol F x ∧
    EndRow F y ∧ p.row x = t.1 ∧ p.col y = t.2

omit [Fintype I] in
theorem outside_isolate (sub : support F ⊆ Z) {x : V} (hx : x ∉ Z) : Isolate F x :=
  Classical.byContradiction fun h => hx (sub (mem_filter.mpr ⟨mem_univ _,h⟩))

omit [Fintype V] [Fintype I] in
theorem outside_add {x y : V} (hx : x ∉ Z) (hy : y ∉ Z) : Frozen F (addArc F x y) Z := by
  intro i j hij
  constructor
  · exact Or.inl
  · rintro (he|⟨rfl,rfl⟩)
    · exact he
    · exact (hij.elim hx hy).elim

omit [Fintype I] in
theorem add_support (sub : support F ⊆ Z) (x y : V) :
    support (addArc F x y) ⊆ insert x (insert y Z) := by
  intro i hi
  by_contra hn
  simp only [mem_insert,not_or] at hn
  have h := outside_isolate sub hn.2.2
  exact (mem_filter.mp hi).2 ⟨(add_ends _ _ _ _).mpr ⟨h.1,hn.1⟩,
    (add_starts _ _ _ _).mpr ⟨h.2,hn.2.1⟩⟩

omit [Fintype V] [Fintype I] in
theorem ProtectedLink.keep {t : I × I} (h : ProtectedLink p J F Z t)
    {Q : DGraph V} {Z' : Finset V} (fr : Frozen F Q Z) (sub : Z ⊆ Z') :
    ProtectedLink p J Q Z' t := by
  obtain ⟨x,y,hx,hy,ix,iy,e,s,r,eq⟩ := h
  exact ⟨x,y,sub hx,sub hy,ix,iy,(fr _ _ (Or.inl hx)).mp e,
    (fr.starts hx).mp s,(fr.ends hy).mp r,eq⟩

omit [Fintype I] in
theorem reserve_links {T : Finset (I × I)} (jsub : support J ⊆ B) (hj : Forest J)
    (actual : Contains G J) (legal : Legal false G) (hb : Balanced (p.map g) J)
    (same : ∀ t ∈ T, g t.1 = g t.2)
    (fresh : ∀ t ∈ T, ∀ D : Finset V, D.card ≤ B.card + 2 * T.card →
      ∃ x y, x ∉ D ∧ y ∉ D ∧ G x y ∧ p.row x = t.1 ∧ p.col y = t.2) :
    ∃ (F : DGraph V) (Z : Finset V), Forest F ∧ Contains G F ∧ Balanced (p.map g) F ∧
      arcCount F ≤ arcCount J + T.card ∧ B ⊆ Z ∧ Z.card ≤ B.card + 2 * T.card ∧
      support F ⊆ Z ∧ Frozen J F B ∧ ∀ t ∈ T, ProtectedLink p J F Z t := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨J,B,hj,actual,hb,by simp,Subset.refl _,by simp,jsub,fun _ _ _ => Iff.rfl,by simp⟩
  | @insert t T hmem ih =>
    have card := card_insert_of_notMem hmem
    obtain ⟨F,Z,hf,sg,bal,sz,sub,maxZ,held,fr,links⟩ := ih
      (fun u hu => same u (mem_insert_of_mem hu))
      (fun u hu D hd => fresh _ (mem_insert_of_mem hu) D (by omega))
    obtain ⟨x,y,hx,hy,edge,rx,cy⟩ := fresh t (mem_insert_self _ _) Z (by omega)
    have fx := outside_isolate held hx
    have fy := outside_isolate held hy
    have jx := outside_isolate (jsub.trans sub) hx
    have jy := outside_isolate (jsub.trans sub) hy
    have ne : x ≠ y := fun e => legal.1 y (e ▸ edge)
    have freeze : Frozen F (addArc F x y) Z := outside_add hx hy
    have bigger : Z ⊆ insert x (insert y Z) := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    refine ⟨addArc F x y,insert x (insert y Z),hf.add fx.1 fy.2 ne (Or.inl fx.2),
      ?_,?_,?_,sub.trans bigger,?_,add_support held x y,fr.trans freeze sub,?_⟩
    · rintro _ _ (he|⟨rfl,rfl⟩)
      · exact sg _ _ he
      · exact edge
    · apply (balanced_iff _ _).mpr
      intro a
      have eq : (p.map g).row x = (p.map g).col y := by
        change g (p.row x) = g (p.col y)
        rw [rx,cy,same t (mem_insert_self _ _)]
      unfold charge
      rw [deficit_add _ _ fx.1 fy.2,eq]
      have he := (balanced_iff _ _).mp bal a
      unfold charge at he
      linarith
    · rw [card,Nat.cast_add,Nat.cast_one]
      linarith [arc_add F x y]
    · have h1 := card_insert_le x (insert y Z)
      have h2 := card_insert_le y Z
      omega
    · intro u hu
      rcases mem_insert.mp hu with rfl|old
      · exact ⟨x,y,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),jx,jy,
          Or.inr ⟨rfl,rfl⟩,(add_starts _ _ _ _).mpr ⟨fx.2,ne⟩,
          (add_ends _ _ _ _).mpr ⟨fy.1,ne.symm⟩,rx,cy⟩
      · exact (links u old).keep freeze bigger

end DenseHC.Factor
