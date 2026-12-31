module

public import CoverMatrix

@[expose] public section
noncomputable section
namespace Multi.CoverScan.MatrixInput

/-- Reindexing a verifier record: gate, edge and auxiliary columns
    may each be ordered independently. The truth rows have one common
    order; incidence uses the very same edge list. Vertex order is fixed
    because the output and the least-vertex tie-break use that order. -/
abbrev reorder (z : MatrixInput) (A : Equiv.Perm (Fin z.a)) (E : Equiv.Perm (Fin z.e))
    (G : Equiv.Perm (Fin z.g)) (R : Equiv.Perm (Fin z.h)) : MatrixInput where
  n := z.n
  a := z.a
  e := z.e
  g := z.g
  h := z.h
  incidence t := z.incidence (E t)
  edgeAt t r := z.edgeAt (E t) (R r)
  auxAt t r := z.auxAt (A t) (R r)
  gateAt t r := z.gateAt (G t) (R r)

variable (z : MatrixInput) (A : Equiv.Perm (Fin z.a)) (E : Equiv.Perm (Fin z.e))
  (G : Equiv.Perm (Fin z.g)) (R : Equiv.Perm (Fin z.h))

lemma reorder_extra (i : Fin z.g) : (z.reorder A E G R).extra i ↔ z.extra (G i) := by
  unfold extra
  constructor
  · rintro ⟨e,a⟩
    constructor
    · intro j h
      exact e (E.symm j) (fun r => by simpa only [reorder,Equiv.apply_symm_apply] using h (R r))
    · intro j h
      exact a (A.symm j) (fun r => by simpa only [reorder,Equiv.apply_symm_apply] using h (R r))
  · rintro ⟨e,a⟩
    constructor
    · intro j h
      exact e (E j) (fun r => by simpa only [reorder,Equiv.apply_symm_apply] using h (R.symm r))
    · intro j h
      exact a (A j) (fun r => by simpa only [reorder,Equiv.apply_symm_apply] using h (R.symm r))

lemma reorder_link (i : Fin z.g) (j : Fin z.e) :
    (z.reorder A E G R).link i j ↔ z.link (G i) (E j) := by
  have perm (p : Fin z.h → Prop) : (∀ r, p (R r)) ↔ ∀ r, p r :=
    (R.surjective.forall (p:=p)).symm
  exact or_congr (perm fun r => z.edgeAt (E j) r → z.gateAt (G i) r)
    (or_congr (perm fun r => z.gateAt (G i) r → z.edgeAt (E j) r)
      (perm fun r => z.gateAt (G i) r ↔ ¬z.edgeAt (E j) r))

lemma reorder_eligible (i : Fin z.g) (v : Fin z.n) :
    (z.reorder A E G R).eligible i v ↔ z.eligible (G i) v := by
  unfold eligible
  simp only [reorder_link]
  exact (E.surjective.forall (p:=fun j => z.link (G i) j → z.incidence j v)).symm

/-- No chosen bijections to the finite truth cube, edge set or dictionary
    need be computed by a user of the extraction theorem. -/
theorem reorder_selected (v : Fin z.n) :
    (z.reorder A E G R).selected v ↔ z.selected v := by
  unfold selected
  simp only [reorder_extra,reorder_eligible]
  exact (G.surjective.exists (p:=fun i => z.extra i ∧ z.eligible i v ∧
    ∀ w, w < v → ¬z.eligible i w)).symm

end Multi.CoverScan.MatrixInput
