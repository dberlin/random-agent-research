module

public import SaturationCost
public import Recovery

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Lookup OrderReversal

attribute [local instance high] tableEq

variable {D : Type} [Fintype D] {m n : ℕ}

private theorem filter_eq {α : Type} (s : Finset α) (p : α → Prop)
    {u v : DecidablePred p} : @Finset.filter α p u s = @Finset.filter α p v s := by
  rw [Subsingleton.elim u v]

private theorem address_hit (f : Fin m → Table D) (b : Bool) (R : Finset (Input D m)) :
    address (binaryTag m) f b R ↔ ∃ i, hit i b R ∧ f i b (dataRow R) := by
  unfold address
  apply exists_congr
  intro i
  apply and_congr
  · rw [Finset.ext_iff]
    simp only [mem_filter,mem_univ,true_and,hit,Clone.matchBits,forall_const]
  · apply iff_of_eq
    apply congrArg (f i b)
    unfold dataRow
    exact filter_eq _ _

private theorem prepare (S : Fin n → Finset D) (A : Finset (Finset D))
    (f : Fin m → Table D) (hm : 0 < m) (inj : Function.Injective f)
    (all : ∀ a ∈ A, mono a ∈ univ.image f)
    (forms : ∀ i, (∃ a ∈ A, f i = mono a) ∨ ∃ x y, f i = edge S {x,y}) :
    ∃ (desc : Descriptor m n) (pos : Finset D → Fin m),
      address (binaryTag m) f = either (edgePart S desc) (auxPart A pos) := by
  have locate (a : Finset D) : ∃ i : Fin m, a ∈ A → f i = mono a := by
    by_cases h : a ∈ A
    · obtain ⟨i,_,eq⟩ := mem_image.mp (all a h)
      exact ⟨i,fun _ => eq⟩
    · exact ⟨⟨0,hm⟩,fun ha => (h ha).elim⟩
  choose pos col using locate
  have classify (i : Fin m) : ∃ z : Option (Fin n × Fin n),
      (∃ a ∈ A, f i = mono a ∧ z = none) ∨ ∃ x y, f i = edge S {x,y} ∧ z = some (x,y) := by
    rcases forms i with ⟨a,h,e⟩|⟨x,y,e⟩
    · exact ⟨none,.inl ⟨a,h,e,rfl⟩⟩
    · exact ⟨some (x,y),.inr ⟨x,y,e,rfl⟩⟩
  choose desc spec using classify
  refine ⟨desc,pos,?_⟩
  funext b R
  apply propext
  rw [address_hit,either]
  constructor
  · rintro ⟨i,live,ok⟩
    rcases spec i with ⟨a,mem,ha,_⟩|⟨x,y,e,h⟩
    · have ep : pos a = i := inj ((col a mem).trans ha.symm)
      exact .inr ⟨a,mem,ep.symm ▸ live,ha ▸ ok⟩
    · exact .inl ⟨x,y,(reads_iff desc x y b R).mpr ⟨i,live,h⟩,e ▸ ok⟩
  · rintro (⟨x,y,h,ok⟩ | ⟨a,mem,h,ok⟩)
    · obtain ⟨i,live,xy⟩ := (reads_iff desc x y b R).mp h
      refine ⟨i,live,?_⟩
      rcases spec i with ⟨_,_,_,no⟩|⟨u,v,e,uv⟩
      · rw [no] at xy; contradiction
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (uv.symm.trans xy))
        rw [e]; exact ok
    · exact ⟨pos a,h,by rw [col a mem]; exact ok⟩

def lookupPrice (m n : ℕ) := binaryLookupBudget (Nat.log 2 m) m (Fintype.card (WordBit n))

def price (m n : ℕ) := lookupPrice m n + overhead m n (Fintype.card (CodeBit n)) (aux n).card

/-- The table theorem is needed for all descriptors, not as per-instance
    advice. Its numerical bound is discharged uniformly below. -/
def CanRead (m n : ℕ) := ∀ desc : Descriptor m n,
  Fits (univ.image (pins (D := CodeBit n) desc)) (lookupPrice m n)

variable {a b c : ℕ}

theorem ordered_selector (v : Labels c a b n) (x : Index c a b (width n c a))
    (hm : 0 < width n c a) (table : CanRead (width n c a) n) :
    Fits {address (binaryTag (width n c a)) (orderedColumns v x)} (price (width n c a) n) := by
  have inj : Function.Injective (orderedColumns v x) := fun _ _ h =>
    x.2.injective ((order v x.1).injective (Subtype.ext h))
  have all (u) (hu : u ∈ aux n) : mono u ∈ univ.image (orderedColumns v x) := by
    have inside : mono u ∈ targets (code n) (aux n) (edges v x.1) :=
      mem_union_left _ (mem_image_of_mem _ hu)
    obtain ⟨j,hj⟩ := (order v x.1).surjective ⟨mono u,inside⟩
    obtain ⟨i,rfl⟩ := x.2.surjective j
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hj⟩
  have forms (i) : (∃ u ∈ aux n, orderedColumns v x i = mono u) ∨
      ∃ r s, orderedColumns v x i = edge (code n) {r,s} := by
    have mem := (order v x.1 (x.2 i)).property
    change orderedColumns v x i ∈ targets (code n) (aux n) (edges v x.1) at mem
    rcases mem_union.mp mem with auxMem|edgeMem
    · obtain ⟨u,hu,e⟩ := mem_image.mp auxMem
      exact .inl ⟨u,hu,e.symm⟩
    · obtain ⟨E,hE,e⟩ := mem_image.mp edgeMem
      obtain ⟨p,_,rfl⟩ := mem_image.mp hE
      exact .inr ⟨v (.inl p.1),v (.inr (p.2,x.1 p)),e.symm⟩
  obtain ⟨desc,pos,e⟩ := prepare (code n) (aux n) (orderedColumns v x) hm inj all forms
  rw [e]
  exact combine _ _ _ _ (table desc)

theorem selector_injective (v : Labels c a b n) :
    Function.Injective (fun x => address (binaryTag (width n c a)) (orderedColumns v x)) :=
  (faithful_address (binaryTag _)).comp (faithful v)

end Multi.OrderedFamily.Saturation
