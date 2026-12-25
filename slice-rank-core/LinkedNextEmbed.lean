module
public import LinkedNextOld
public import LinkedNextLabels
public import LinkedNextPencil
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset PrimaryBuild
variable {k : ℕ} {J F : Type} (base : Out k J)
attribute [local instance] axisEq

def oldIn : ∀ i, Old k i → X k J i
  | (false,none) => fun u => .inl (.inl u)
  | (false,some false) => fun u => .inl (.inl u)
  | (false,some true) => fun u => .inl (.inl u)
  | (true,none) => Sum.inl
  | (true,some false) => fun _ => (0 : E k)
  | (true,some true) => fun _ => base

def auxIn : ∀ i, Aux k i → X k J i
  | (false,none) => fun u => .inl (.inr u)
  | (false,some false) => fun u => .inl (.inr u)
  | (false,some true) => fun u => .inl (.inr u)
  | (true,none) => Sum.inr
  | (true,some false) => fun _ => (0 : E k)
  | (true,some true) => fun _ => base

def lastLetter : E k ↪ X k J h := Function.Embedding.refl _

theorem oldIn_inj : ∀ i ∈ four, Function.Injective (oldIn base i) := by
  intro i hi; simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact Sum.inl_injective
  all_goals exact fun _ _ e => Sum.inl.inj (Sum.inl.inj e)

theorem auxIn_inj : ∀ i ∈ four, Function.Injective (auxIn base i) := by
  intro i hi; simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact Sum.inr_injective
  all_goals exact fun _ _ e => Sum.inr.inj (Sum.inl.inj e)

abbrev extended [Field F] (R : P₁ k → (∀ i, Old k i) → F) : P k → (∀ i, X k J i) → F :=
  rows four R (oldIn base) (lastLetter (k := k))

theorem supported [Field F] {R : P₁ k → (∀ i, Old k i) → F}
    (supp : ∀ r x, ¬ oldGood x → R r x = 0) (r : P k) (x : ∀ i, X k J i)
    (bad : ¬ good k (x a,x b)) : extended base R r x = 0 := by
  unfold extended rows copy
  split
  · rename_i hit
    have no : ¬ oldGood (back (oldIn base) x) := by
      rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
      apply bad
      have eq (i) (hi : i ∈ four) : x i = oldIn base i (back (oldIn base) x i) :=
        (Function.invFun_eq (hit i hi)).symm
      exact ⟨⟨v,(eq a (by simp [four])).trans (congrArg (oldIn base a) hv)⟩,
        ⟨w,(eq b (by simp [four])).trans (congrArg (oldIn base b) hw)⟩⟩
    rw [supp _ _ no,zero_mul]
  · exact zero_mul _

theorem rich [Field F] {R : P₁ k → (∀ i, Old k i) → F}
    (span : ∀ x y z u, point four F (oldPoint x y z u) ∈ Submodule.span F (Set.range R))
    (L : Labels k) (pos : 0 < t k) : (L.guard base pos).Rich (extended base R) := by
  rintro ⟨u,v⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  change u = Sum.inl (Sum.inl (Sum.inl x)) at hx
  change v = Sum.inl (Sum.inl (Sum.inl y)) at hy
  subst u v
  have room : t k ≤ t k*k+1 := by
    have hk : 0 < k := Nat.pos_of_mul_pos_left pos
    exact (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_succ _)
  let z := Fin.castLEEmb room
  let l : Fin (t k) ↪ X k J c := ⟨fun r => .inl (.inl (.inl (z r))),fun _ _ e =>
    z.injective (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e)))⟩
  refine ⟨l,fun r => ?_⟩
  let p : ∀ i, X k J i := tuple (.inl (.inl (.inl x))) (.inl (.inl (.inl y))) (l r) (.inl 0) 0 base
  refine ⟨p,rfl,rfl,?_⟩
  rw [← inputs_eq]
  refine span_step (oldIn_inj base) (lastLetter (J := J)) (span x y (z r) 0) (z := 0) ?_ rfl
  intro i hi; simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

/-- The `YC | XD` pairing supplies exactly `t²` independent contractions.
There are `t` new batches on E, in addition to the single link. -/
theorem second (F : Type) [Field F] [∀ i, Nonempty (Aux k i)] (hk : 2 ≤ k)
    (L : Labels k) (pos : 0 < t k) :
    ∃ (cuts : Fin (12*t k+1) → Cut I) (R : P₁ k → (∀ i, Old k i) → F),
      (∀ j, o ∉ (cuts j).fixed) ∧ PrimaryOn (univ.erase o) F cuts (extended base R) ∧
      LinkedOn four R (oldIn base) (auxIn base) lastLetter cuts ∧
      (L.guard base pos).Rich (extended base R) ∧
      ∀ r x, ¬ good k (x a,x b) → extended base R r x = 0 := by
  obtain ⟨c₀,R,ec,sys,span,supp⟩ := unmarked F hk
  obtain ⟨c₁,eb,aux⟩ := pencil (Z := Aux k) (a := a) (b := b) (c := c) (d := d)
    (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) hk
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  have sep : ∀ i ∈ four, ∀ y z, oldIn base i y ≠ auxIn base i z := by
    intro i hi; simp only [four,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> intro _ _ eq <;> cases eq
  have same : ∀ i ∉ four, ∀ y z, oldIn base i y = auxIn base i z := by
    rintro ⟨(_|_),(_|(_|_))⟩ hi <;> first | exact fun _ _ => rfl | exact (hi (by simp [four,d,c,b,a])).elim
  have ne : four.Nonempty := insert_nonempty _ _
  have hh : h ∉ four := by simp [four,h,d,c,b,a]
  have sub : ({c,b} : Finset I) ⊆ four := by simp [four,Finset.subset_iff]
  have ext : ∃ i, i ∉ insert h four := ⟨o,by simp [four,o,h,d,c,b,a]⟩
  have link := Linked.step (t := t k) sys (aux F) ec eb ne hh sub ext (Nat.mul_pos pos pos)
    (oldIn base) (auxIn base) (oldIn_inj base) (auxIn_inj base) sep same lastLetter
  have early := Primary.stepCuts_early ec eb (t k) ne hh sub ext
  have len : 12*t k+1 = (7*t k+1)+(4*(k*k)-1)+1+t k := by unfold t at pos ⊢; omega
  rw [len,← inputs_eq]
  exact ⟨_,R,fun j mem => (show o ∉ insert h four by simp [four,o,h,d,c,b,a]) (early j mem),link.1,link.2,
    rich base span L pos,supported base supp⟩

#check rich
#print axioms rich
#check second
#print axioms second
end SliceCore.Block.Joint.TwoList.Linked.Next
