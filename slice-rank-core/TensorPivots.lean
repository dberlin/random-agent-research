module

public import PivotDescent
public import TensorBasis
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module MvPolynomial
variable {m n p : ℕ} {K F : Type} [Fintype K] [Field F]

/-- Lexicographic order suffices for the three-axis argument: no comparisons
of volumes are used, only initial rectangles and coordinate swaps. -/
abbrev Key (m n p : ℕ) := Fin m ×ₗ Fin n ×ₗ Fin p

def key : Grid m n p ≃ Key m n p where
  toFun i := toLex (i.1, toLex (i.2.1, i.2.2))
  invFun i := ((ofLex i).1,(ofLex (ofLex i).2).1,(ofLex (ofLex i).2).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem earlier {u v : Grid m n p} :
    key u < key v ↔ u.1 < v.1 ∨ u.1 = v.1 ∧
      (u.2.1 < v.2.1 ∨ u.2.1 = v.2.1 ∧ u.2.2 < v.2.2) := by
  change toLex (u.1, toLex u.2) < toLex (v.1, toLex v.2) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex]

def coordinates (x : Params m n p → F) (i : Key m n p) : Dual F (Grid m n p → F) :=
  (LinearMap.proj (key.symm i)).comp (change x)

/-- The columns are the generators of the augmented vector space, not only the
fixed factors. The variables are shared across all columns and all systems. -/
def polyRows (T : K → Grid m n p → F) : Matrix (Key m n p) K (MvPolynomial (Params m n p) F) :=
  Matrix.of fun i k =>
    let a := key.symm i
    ∑ j : Grid m n p, X (.inl (a.1,j.1)) * X (.inr (.inl (a.2.1,j.2.1))) *
      X (.inr (.inr (a.2.2,j.2.2))) * C (T k j)

omit [Fintype K] in
theorem eval_rows (T : K → Grid m n p → F) (x : Params m n p → F) (i : Key m n p) (k : K) :
    (polyRows T).map (eval x) i k = coordinates x i (T k) := by
  simp only [polyRows, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, eval_X, eval_C]
  rfl

private def relabel (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (c : Equiv.Perm (Fin p))
    (x : Params m n p → F) : Params m n p → F
  | .inl (i,j) => x (.inl (a i,j))
  | .inr (.inl (i,j)) => x (.inr (.inl (b i,j)))
  | .inr (.inr (i,j)) => x (.inr (.inr (c i,j)))

private def permute (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (c : Equiv.Perm (Fin p))
    (i : Key m n p) := key (a (key.symm i).1,b (key.symm i).2.1,c (key.symm i).2.2)

omit [Fintype K] in
private theorem permute_rows (T : K → Grid m n p → F) (x : Params m n p → F)
    (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (c : Equiv.Perm (Fin p)) :
    (polyRows T).map (eval (relabel a b c x)) =
      ((polyRows T).map (eval x)).submatrix (permute a b c) id := by
  ext i k
  rw [Matrix.submatrix_apply,eval_rows,eval_rows]
  rfl

private theorem swap_lt {l : ℕ} {x y z : Fin l} (h : x ≤ y) (hz : z < x) :
    Equiv.swap x y z < y := by
  rw [Equiv.swap_apply_of_ne_of_ne hz.ne (hz.trans_le h).ne]
  exact hz.trans_le h

private theorem swap_earlier {u v : Grid m n p} (hu : u.1 ≤ v.1)
    (hv : u.2.1 ≤ v.2.1) (hw : u.2.2 ≤ v.2.2) (i : Key m n p) (lt : i < key u) :
    permute (Equiv.swap u.1 v.1) (Equiv.swap u.2.1 v.2.1) (Equiv.swap u.2.2 v.2.2) i < key v := by
  obtain ⟨j,rfl⟩ := key.surjective i
  rw [earlier] at lt
  simp only [permute, Equiv.symm_apply_apply, earlier]
  rcases lt with h | ⟨e,h | ⟨d,h⟩⟩
  · exact .inl (swap_lt hu h)
  · exact .inr ⟨by rw [e, Equiv.swap_apply_left], .inl (swap_lt hv h)⟩
  · exact .inr ⟨by rw [e, Equiv.swap_apply_left], .inr ⟨by rw [d, Equiv.swap_apply_left], swap_lt hw h⟩⟩

private theorem coord_pivot {U : Submodule F (Grid m n p → F)} (b : Basis K F U)
    (x : Params m n p → F) (i : Key m n p) :
    i ∈ probePivots (coordinates x) U ↔
    i ∈ probePivots (fun j => LinearMap.proj j)
      ((polyRows (fun k => (b k).val)).map (eval x)).mulVecLin.range := by
  let A := (polyRows (fun k => (b k).val)).map (eval x)
  have expand (w : K → F) (j : Key m n p) :
      A.mulVecLin w j = coordinates x j ((∑ k, w k • b k : U).val) := by
    change (∑ k, A j k * w k) = coordinates x j (U.subtype _)
    simp only [map_sum, map_smul, smul_eq_mul, A, eval_rows, Submodule.subtype_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mem_probePivots,mem_probePivots]
  constructor
  · rintro ⟨u,ne,zero⟩
    refine ⟨⟨_,b.repr u,rfl⟩,?_,?_⟩
    · change A.mulVecLin (b.repr u) i ≠ 0
      rwa [expand,b.sum_repr]
    · intro j hj
      change A.mulVecLin (b.repr u) j = 0
      rw [expand,b.sum_repr]
      exact zero j hj
  · rintro ⟨⟨_,w,rfl⟩,ne,zero⟩
    refine ⟨∑ k, w k • b k,?_,?_⟩
    · rw [← expand]; exact ne
    · intro j hj
      rw [← expand]; exact zero j hj

/-- Coordinatewise downward closure after a single simultaneous specialization. -/
theorem down_pivots {U : Submodule F (Grid m n p → F)} (b : Basis K F U)
    {x : Params m n p → F} (h : MaximalTests (polyRows (fun k => (b k).val)) x)
    {u v : Grid m n p} (hu : u.1 ≤ v.1) (hv : u.2.1 ≤ v.2.1) (hw : u.2.2 ≤ v.2.2)
    (pivot : key v ∈ probePivots (coordinates x) U) : key u ∈ probePivots (coordinates x) U := by
  let a := Equiv.swap u.1 v.1
  let d := Equiv.swap u.2.1 v.2.1
  let c := Equiv.swap u.2.2 v.2.2
  have target : permute a d c (key u) = key v := by simp [permute,a,d,c]
  have inv : Function.Involutive (permute a d c) := by
    intro i
    simp [permute,a,d,c]
  rw [coord_pivot b x] at pivot ⊢
  apply h.lower _ inv _ (permute_rows _ x a d c)
  · rw [target]
    exact swap_earlier hu hv hw
  · rwa [target]

/-- One invertible product of three matrices makes the pivots downward closed
for every space in the family. The matrices themselves are defined over B. -/
theorem common_pivots {J : Type} [Finite J] (B : Subfield F) [Infinite B]
    (U : J → Submodule F (Grid m n p → F)) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      ∀ j, IsLowerSet {i : Grid m n p | key i ∈ probePivots (coordinates x) (U j)} := by
  let b (j : J) := Module.finBasis F (U j)
  let D : Option J → Type
    | none => Grid m n p
    | some j => Fin (finrank F (U j))
  let _ : ∀ j, Fintype (D j) := fun j => by cases j <;> simp only [D] <;> infer_instance
  let T : ∀ j, D j → Grid m n p → F
    | none => fun i => Pi.single i 1
    | some j => fun k => (b j k).val
  obtain ⟨z,h⟩ := maximal_tests B (D := D) (fun j => polyRows (T j))
  let x : Params m n p → F := fun a => z a
  refine ⟨x,fun a => (z a).property,?_,?_⟩
  · let s := (Finset.univ : Finset (Key m n p))
    let r : ↥s → Grid m n p := fun i => key.symm i.val
    have atRows (y : Params m n p → F) :
        rowTest ((polyRows (T none)).map (eval y)) s id = (matrix y).submatrix r id := by
      ext i k
      rw [rowTest, Matrix.submatrix_apply, eval_rows]
      change change y (Pi.single k 1) (r i) = matrix y (r i) k
      simp [change_apply,Pi.single_apply,matrix]
    apply change_injective
    intro y
    have best := h none s id y
    rw [atRows,atRows] at best
    let l : Grid m n p → ↥s := fun i => ⟨key i,Finset.mem_univ _⟩
    have rev := ((matrix y).submatrix r id).rank_submatrix_le l id
    have same : ((matrix y).submatrix r id).submatrix l id = matrix y := rfl
    rw [same] at rev
    exact rev.trans (best.trans ((matrix x).rank_submatrix_le r id))
  · intro j v u le pivot
    exact down_pivots (b j) (x := x) (h (some j)) le.1 le.2.1 le.2.2 pivot

#check common_pivots
#print axioms common_pivots
#check down_pivots
#print axioms down_pivots
end SliceCore.Block.TensorBasis
