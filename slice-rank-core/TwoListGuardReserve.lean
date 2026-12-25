module

public import TwoListGuardRank
public import TwoListGuard

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Layout
open Classical Finset Rectangular

variable {I J D V F : Type} {X : I → Type} {a b c o : I} [Field F]
  {M : Layout X J D a b c o}

/-- Combinatorial reservations before choosing coefficients or a field.
`none` is the extra letter; the extra output is shared across all groups. -/
structure Reserve (M : Layout X J D a b c o) (V : Type) where
  primary : D
  target : (M.sector primary).target = o
  past : ∀ i, i ≠ o → i ∈ (M.sector primary).past
  φ : J → ∀ i, Option V ↪ X i
  Y : V ↪ X b
  keyY : ∀ w, (M.key w).2 ∈ Set.range Y
  pointY : ∀ d, b ∈ (M.sector d).past ∧ ∀ w, (M.sector d).pt w b ∈ Set.range Y
  original : ∀ j v, (M.sector primary).region (φ j a v)
  star : ∀ j, φ j c none = M.star
  shared : ∀ j k, φ j o none = φ k o none
  assigned : ∀ j, M.label (φ j a none,φ j b none) = φ j o none
  reserved : ∀ j v p, M.label p ≠ φ j o (some v)
  group : ∀ j k v, (M.sector primary).live k (target.symm ▸ φ j o (some v)) ↔ k = j
  diagonal : ∀ j v i, i ≠ o → (M.sector primary).pt (target.symm ▸ φ j o (some v)) i = φ j i (some v)
  extra : ∀ j v, (M.sector primary).pt (target.symm ▸ φ j o none) c ≠ φ j c (some v)

namespace Reserve
variable (W : Reserve M V)

private theorem supp (x : ∀ i, X i) (hy : x b ∉ Set.range W.Y) :
    (∀ j, ¬ M.marked j x) ∨ (x c = M.star ∧ ∀ j, M.marked j x) := by
  have away : (x a,x b) ∉ Set.range M.key := by
    rintro ⟨w,hw⟩
    exact hy (by simpa [hw] using W.keyY w)
  by_cases h : x c = M.star
  · by_cases l : M.label (x a,x b) = x o
    · exact .inr ⟨h,fun _ => by simp [marked,away,h,l]⟩
    · exact .inl fun _ => by simp [marked,away,h,l]
  left
  intro j
  simp only [marked,ite_eq_right away,ite_eq_right h]
  rintro ⟨d,_,_,eq⟩
  exact hy (by rw [eq b (W.pointY d).1]; exact (W.pointY d).2 _)

private theorem shape (j k : J) (x : I → Option V) :
    M.marked k (fun i => W.φ j i (x i)) ↔ (k = j ∧ ∃ v, ∀ i, x i = some v) ∨
      ∀ i ∈ ({a,b,c,o} : Finset I), x i = none := by
  let y (i : I) := W.φ j i (x i)
  have away : (y a,y b) ∉ Set.range M.key := by
    rintro ⟨w,e⟩
    exact M.away W.primary w (by rw [e]; exact W.original _ _)
  have hstar : y c = M.star ↔ x c = none := by
    rw [← W.star j]; exact (W.φ j c).injective.eq_iff
  have id (v : Option V) (h : x o = v) :
      y (M.sector W.primary).target = (W.target.symm ▸ W.φ j o v) := by
    have move (i : I) (hi : i = o) : y i = (hi.symm ▸ W.φ j o v) := by
      subst i; simp [y,h]
    exact move _ W.target
  change M.marked k y ↔ _
  simp only [marked,ite_eq_right away]
  by_cases eq : x c = none
  · rw [ite_eq_left (hstar.mpr eq)]
    have no : ¬ ∃ v, ∀ i, x i = some v := by
      rintro ⟨v,hv⟩
      rw [hv c] at eq
      contradiction
    cases ho : x o with
    | none =>
      have ho' : y o = W.φ j o none := by simp [y,ho]
      rw [ho',← W.assigned j,M.label.injective.eq_iff]
      simp [no,eq,ho,y,(W.φ j a).injective.eq_iff,(W.φ j b).injective.eq_iff]
    | some v =>
      have no' : M.label (y a,y b) ≠ y o := by simpa [y,ho] using W.reserved j v (y a,y b)
      simp [no,no',ho]
  rw [ite_eq_right (mt hstar.mp eq)]
  have no : ¬ ∀ i ∈ ({a,b,c,o} : Finset I), x i = none := fun h => eq (h c (by simp))
  rw [or_iff_left no]
  constructor
  · rintro ⟨d,reg,live,hit⟩
    obtain rfl := M.disjoint d W.primary _ reg (W.original j (x a))
    cases hx : x o with
    | none =>
      have e := hit c (W.past c M.co)
      rw [id _ hx] at e
      cases hc : x c with
      | none => contradiction
      | some v => exact (W.extra j v (by simpa [y,hc] using e.symm)).elim
    | some v =>
      rw [id _ hx] at live hit
      refine ⟨(W.group _ _ _).mp live,v,fun i => ?_⟩
      by_cases ho : i = o
      · exact ho.symm ▸ hx
      apply (W.φ j i).injective
      exact (hit i (W.past i ho)).trans (W.diagonal j v i ho)
  · rintro ⟨rfl,v,hv⟩
    refine ⟨W.primary,W.original _ _,?_,?_⟩
    · rw [id _ (hv o)]; exact (W.group _ _ _).mpr rfl
    · intro i hi
      have ho : i ≠ o := by
        intro e
        exact (M.sector W.primary).later ((e.trans W.target.symm) ▸ hi)
      rw [id _ (hv o),W.diagonal _ _ _ ho]
      exact congrArg (W.φ _ i) (hv i)

variable [Fintype J] [Nonempty J] [Fintype V]

def box (i : I) : Finset (X i) :=
  insert (W.φ (Classical.arbitrary J) i none)
    ((univ.image (fun p : J × V => W.φ p.1 i (some p.2))) ∪
      (if i = o then ∅ else univ.image (fun j => W.φ j i none)))

theorem size : (W.box o).card ≤ Fintype.card J * Fintype.card V + 1 := by
  simp only [box,ite_true,union_empty]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by rw [card_univ,Fintype.card_prod])) _)

private theorem inside (j i v) : W.φ j i v ∈ W.box i := by
  cases v with
  | some v => exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(j,v),mem_univ _,rfl⟩))
  | none =>
    by_cases h : i = o
    · subst i; rw [W.shared j (Classical.arbitrary J)]; exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_union_right _ (by rw [ite_eq_right h]; exact mem_image_of_mem _ (mem_univ j)))

variable [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]

/-- The identical output box works for every field, all nonzero mixtures, and
any family of nontrivial cuts containing the two indicated singleton cuts. -/
theorem ranks {R : Set (Pattern I)} (hr : R.Nonempty) (hp : ∀ P ∈ R, 1 < P.parts.card)
    (hb : Slice R b) (hc : Slice R c) (α : J → F) (nz : ∃ j, α j ≠ 0) :
    let T := fun x => ∑ j, α j * M.data F j x
    let r := Fintype.card V + (if (∑ j, α j) = 0 then 0 else 1)
    rank hr T = r ∧ rank hr (Rect.keep W.box T) = r := by
  exact exact_on_box hr hp hb hc W.Y M.star M.marked W.box {a,b,c,o} (by simp)
    (fun j i => W.φ j i) W.inside W.supp W.shape α nz

#check size
#print axioms size
#check ranks
#print axioms ranks
end Reserve
end SliceCore.Block.Joint.TwoList.Layout
