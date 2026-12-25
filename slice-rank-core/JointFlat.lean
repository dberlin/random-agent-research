module

public import JointCells

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]

/-- Index both sides by full tuples, ignoring coordinates on the other side. -/
def fullCut (f : (∀ a, X a) → K) (S : Finset (Fin m)) : Matrix (∀ a, X a) (∀ a, X a) K :=
  Matrix.of fun x y => f (fun a => if a ∈ S then x a else y a)

/-- Repeating rows and columns does not change the rank of a cut. -/
theorem fullCut_rank (f : (∀ a, X a) → K) (P : Fin m → Prop) [DecidablePred P] :
    (fullCut f (univ.filter P)).rank = (cutMatrix P f).rank := by
  let e := Equiv.piEquivPiSubtypeProd P X
  let u := fun x => (e x).1
  let v := fun x => (e x).2
  have eq : fullCut f (univ.filter P) = (cutMatrix P f).submatrix u v := by
    ext x y
    change f _ = f (e.symm (u x, v y))
    congr 1
    funext a
    by_cases h : P a <;> simp [e, u, v, h]
  rw [eq]
  refine (rank_on_support _ u v ?_).symm
  intro r s _
  exact ⟨⟨e.symm (r, s), congrArg Prod.fst (e.apply_symm_apply (r, s))⟩,
    ⟨e.symm (r, s), congrArg Prod.snd (e.apply_symm_apply (r, s))⟩⟩

/-- Exchanging the sides of a cut transposes its matrix. -/
theorem fullCut_compl (f : (∀ a, X a) → K) (S : Finset (Fin m)) :
    (fullCut f Sᶜ).rank = (fullCut f S).rank := by
  have eq : fullCut f Sᶜ = (fullCut f S).transpose := by
    ext x y
    simp [fullCut, ite_not]
  rw [eq, Matrix.rank_transpose]

/-- The empty cut repeats a single row. -/
theorem fullCut_empty (f : (∀ a, X a) → K) : (fullCut f ∅).rank ≤ 1 := by
  let D := Matrix.of fun (_ : Unit) (y : ∀ a, X a) => f y
  have eq : fullCut f ∅ = D.submatrix (fun _ => ()) id := by
    ext x y
    simp [fullCut, D]
  rw [eq]
  exact (D.rank_submatrix_le _ _).trans (by simpa using D.rank_le_card_height)

#check fullCut_rank
#print axioms fullCut_rank
#check fullCut_compl
#print axioms fullCut_compl
#check fullCut_empty
#print axioms fullCut_empty
end SliceCore.Block.Joint
