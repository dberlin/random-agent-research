module

public import JointCells

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]

/-- Group the axes into `S`, `T` and the remainder. Repeating unused coordinates
in the three inputs lets us compare all projections by submatrices. -/
theorem grouped_rank (f : (∀ a, X a) → K) (S T : Finset (Fin m)) (disj : Disjoint S T) :
    (Matrix.of fun x y : (∀ a, X a) => f (fun a => if a ∈ S then x a else y a)).rank ≤
    (Matrix.of fun x y : (∀ a, X a) => f (fun a => if a ∈ T then x a else y a)).rank *
    (Matrix.of fun x y : (∀ a, X a) => f (fun a => if a ∈ S ∪ T then x a else y a)).rank := by
  let join := fun (x y : ∀ a, X a) (a : Fin m) => if a ∈ S then x a else y a
  let g := fun x y z : (∀ a, X a) => f (fun a => if a ∈ T then y a else join x z a)
  let D := Matrix.of fun x (p : (∀ a, X a) × (∀ a, X a)) => g x p.1 p.2
  let B := Matrix.of fun x y : (∀ a, X a) => f (fun a => if a ∈ T then x a else y a)
  let C := Matrix.of fun x y : (∀ a, X a) => f (fun a => if a ∈ S ∪ T then x a else y a)
  have diag : (Matrix.of fun x y => f (join x y)) = D.submatrix id (fun y => (y, y)) := by
    ext x y
    change f (join x y) = f (fun a => if a ∈ T then y a else join x y a)
    apply congrArg f
    funext a
    by_cases h : a ∈ T
    · simp [join, h, disjoint_left.mp disj.symm h]
    · simp [h]
  change (Matrix.of fun x y => f (join x y)).rank ≤ B.rank * C.rank
  rw [diag]
  refine (D.rank_submatrix_le id (fun y => (y, y))).trans ((rank_le_mul_rank g).trans ?_)
  let merge := fun p : (∀ a, X a) × (∀ a, X a) => join p.1 p.2
  refine Nat.mul_le_mul (B.rank_submatrix_le id merge) ?_
  have eq : (Matrix.of fun z (p : (∀ a, X a) × (∀ a, X a)) => g p.1 p.2 z) =
      C.transpose.submatrix id (fun p => join p.1 p.2) := by
    ext z p
    change f (fun a => if a ∈ T then p.2 a else join p.1 z a) =
      f (fun a => if a ∈ S ∪ T then join p.1 p.2 a else z a)
    apply congrArg f
    funext a
    by_cases h : a ∈ S
    · simp [join, h, disjoint_left.mp disj h]
    · simp [join, h]
  rw [eq]
  exact (C.transpose.rank_submatrix_le id merge).trans_eq C.rank_transpose

#check grouped_rank
#print axioms grouped_rank

end SliceCore.Block.Joint
