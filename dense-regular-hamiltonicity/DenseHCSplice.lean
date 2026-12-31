module

public import DenseHCHelpers

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type}

noncomputable def fixRow (p q : Labels V I) (i : V) : Labels V I :=
  ⟨fun j => if j = i then p.row i else q.row j,q.col⟩

variable {G F : DGraph V} {p q : Labels V I} {i x y : V}

theorem ignore_row (p : Labels V I) (taken : ¬ EndRow F i)
    (bal : Balanced q F) (wire : Wired q F) : Balanced (fixRow p q i) F ∧ Wired (fixRow p q i) F := by
  have same : ∀ j, EndRow F j → (fixRow p q i).row j = q.row j := by
    intro j hj
    exact ite_eq_right (fun h : j = i => taken (h ▸ hj))
  constructor
  · apply (balanced_iff _ _).mpr
    intro a
    have eq : charge (fixRow p q i) F a = charge q F a := by
      apply congrArg (fun z => z - size (fun j => StartCol F j ∧ q.col j = a))
      apply size_eq
      intro j
      exact and_congr_right fun hj => by rw [same j hj]
    exact eq.trans ((balanced_iff _ _).mp bal a)
  · intro P L edges ends starts
    apply wire P L edges _ starts
    intro j hj
    rw [← same j hj]
    exact ends j hj

/-- If the row changes while still exposed, append a fresh helper with matching
column. Its unconsumed twin forces equality of the two missing wire colors. -/
theorem splice_wire (p : Labels V I) (hx : Isolate F x)
    (hy : Isolate F y) (ix : i ≠ x) (iy : i ≠ y) (xy : x ≠ y)
    (matchCol : q.row i = q.col x) (row : q.row x = q.row y) (col : q.col x = q.col y)
    (wire : Wired q F) : Wired (fixRow p q i) (addArc F i x) := by
  intro P L edges ends starts
  have er : ∀ a, EndRow F a → a ≠ i → (P a ↔ L (q.row a)) := by
    intro a he hne
    have h := ends a ((add_ends _ _ _ _).mpr ⟨he,hne⟩)
    simpa only [fixRow,ite_eq_right hne] using h
  have sc : ∀ a, StartCol F a → a ≠ x → (P a ↔ L (q.col a)) := by
    intro a he hne
    exact starts a ((add_starts _ _ _ _).mpr ⟨he,hne⟩)
  have endx : P x ↔ L (q.col x) := by
    refine (er _ hx.1 ix.symm).trans ?_
    rw [row,col]
    exact (er _ hy.1 iy.symm).symm.trans (sc _ hy.2 xy.symm)
  apply wire P L (fun a b h => edges _ _ (Or.inl h))
  · intro a ha
    by_cases eq : a = i
    · subst a
      rw [matchCol]
      exact (edges i x (Or.inr ⟨rfl,rfl⟩)).trans endx
    · exact er _ ha eq
  · intro a ha
    by_cases eq : a = x
    · subst a; exact endx
    · exact sc _ ha eq

variable [Fintype V]

theorem fixRow_progress (bad : p.row i ≠ q.row i) :
    changes p (fixRow p q i) + 1 = changes p q := by
  have eq : errors p.row (fixRow p q i).row = errors p.row q.row - 1 := by
    have e : errors p.row (fixRow p q i).row = size (fun v => p.row v ≠ q.row v ∧ v ≠ i) := by
      apply size_eq
      intro v
      by_cases h : v = i <;> simp [fixRow,h]
    rw [e,size_removed]
    simp [ind,bad,errors]
  unfold changes
  rw [eq]
  change errors p.row q.row - 1 + errors p.col q.col + 1 = _
  ring

theorem splice_balanced (p : Labels V I) (free : EndRow F i) (hx : Isolate F x)
    (matchCol : q.row i = q.col x) (bal : Balanced q F) :
    Balanced (fixRow p q i) (addArc F i x) := by
  apply (balanced_iff _ _).mpr
  intro a
  have old := (balanced_iff _ _).mp bal a
  have e : charge q (addArc F i x) a = 0 := by
    unfold charge
    rw [deficit_add _ _ free hx.2,matchCol]
    unfold charge at old
    linarith
  have eq : charge (fixRow p q i) (addArc F i x) a = charge q (addArc F i x) a := by
    apply congrArg (fun z => z - size (fun j => StartCol (addArc F i x) j ∧ q.col j = a))
    apply size_eq
    intro j
    apply and_congr_right
    intro h
    have ne := ((add_ends _ _ _ _).mp h).2
    simp [fixRow,ne]
  exact eq.trans e

/-- A wire uses only one of its endpoints when the other copy of its physical
vertex is already occupied. This covers singleton and internal vertices too. -/
theorem splice_row [Fintype I] (hf : Forest F) (act : Contains G F) (bal : Balanced q F)
    (wire : Wired q F) (bad : p.row i ≠ q.row i)
    (many : 2 * arcCount F + changes p q + Fintype.card (I × I) < outTo G i (p.Y (q.row i))) :
    ∃ T, Forest T ∧ Contains G T ∧ Balanced (fixRow p q i) T ∧ Wired (fixRow p q i) T ∧
      arcCount T ≤ arcCount F + 1 := by
  by_cases he : EndRow F i
  · obtain ⟨x,y,xy,⟨matchCol,gix⟩,hx,rx,cx,hy,ry,rxy,cxy⟩ :=
      duplicate_helper p q F (fun j => p.Y (q.row i) j ∧ G i j) many
    have ix : i ≠ x := fun e => bad (e.symm ▸ rx)
    have iy : i ≠ y := fun e => bad (e.symm ▸ ry)
    have mc : q.row i = q.col x := matchCol.symm.trans cx
    refine ⟨addArc F i x,hf.add he hx.2 ix (Or.inr hx.1),?_,splice_balanced p he hx mc bal,
      splice_wire p hx hy ix iy xy mc rxy cxy wire,arc_add _ _ _⟩
    rintro a b (e|⟨rfl,rfl⟩)
    · exact act _ _ e
    · exact gix
  · obtain ⟨b,w⟩ := ignore_row p he bal wire
    exact ⟨F,hf,act,b,w,by linarith⟩

end DenseHC.Factor
