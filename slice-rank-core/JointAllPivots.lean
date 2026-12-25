module

public import JointBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module MvPolynomial

variable {m n : ℕ} {K : Type} [Field K] {D : Type}

private def rows (T : D → Table (Fin m) (Fin n) K) :
    Matrix (Lex (Positions m n)) D (MvPolynomial (Parameters m n) K) :=
  Matrix.of fun i k => ∑ j : Positions m n, (∏ a, X (a, i a, j a)) * C (T k j)

private theorem eval_rows (T : D → Table (Fin m) (Fin n) K) (x : Parameters m n → K)
    (i : Lex (Positions m n)) (k : D) :
    (rows T).map (eval x) i k = axisChange x (T k) (ofLex i) := by
  simp only [rows, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_prod, eval_X, eval_C]
  rfl

private theorem map_pivot [Fintype D] {U : Submodule K (Table (Fin m) (Fin n) K)}
    (b : Basis D K U) (x : Parameters m n → K) (i : Lex (Positions m n)) :
    i ∈ probePivots (reading toLex) (U.map (axisChange x)) ↔
    i ∈ probePivots (fun j => LinearMap.proj j)
      ((rows (fun k => (b k).val)).map (eval x)).mulVecLin.range := by
  let A := (rows (fun k => (b k).val)).map (eval x)
  have expand (w : D → K) (j : Lex (Positions m n)) :
      A.mulVecLin w j = reading toLex j (axisChange x (∑ k, w k • b k : U).val) := by
    change (∑ k, A j k * w k) = ((reading toLex j).comp ((axisChange x).comp U.subtype)) _
    simp only [map_sum, map_smul, smul_eq_mul, A, eval_rows]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mem_probePivots, mem_probePivots]
  constructor
  · rintro ⟨⟨_, u, hu, rfl⟩, ne, zero⟩
    let v : U := ⟨u, hu⟩
    refine ⟨⟨_, b.repr v, rfl⟩, ?_, ?_⟩
    · change A.mulVecLin (b.repr v) i ≠ 0
      rwa [expand, b.sum_repr]
    · intro j hj
      change A.mulVecLin (b.repr v) j = 0
      rw [expand, b.sum_repr]
      exact zero j hj
  · rintro ⟨⟨_, w, rfl⟩, ne, zero⟩
    let v : U := ∑ k, w k • b k
    refine ⟨⟨_, v.val, v.property, rfl⟩, ?_, ?_⟩
    · exact (expand w i).symm ▸ (show A.mulVecLin w i ≠ 0 from ne)
    · intro j hj
      exact (expand w j).symm.trans (zero j hj)

/-- Each swap preserves the first difference before the lower row, moving
that difference strictly before the upper row. -/
private theorem lower_pivot [Fintype D] {U : Submodule K (Table (Fin m) (Fin n) K)}
    (b : Basis D K U) {x : Parameters m n → K}
    (h : MaximalTests (rows (fun k => (b k).val)) x) :
    Down positionIndex {i | toLex i ∈ probePivots (reading toLex) (U.map (axisChange x))} := by
  intro v pivot u le
  let σ (a : Fin m) := Equiv.swap (u a) (v a)
  let τ (i : Lex (Positions m n)) := toLex (fun a => σ a (i a))
  let y : Parameters m n → K := fun p => x (p.1, σ p.1 p.2.1, p.2.2)
  have inv : Function.Involutive τ := by
    intro i
    apply ofLex.injective
    funext a
    simp [τ, σ]
  have target : τ (toLex u) = toLex v := by simp [τ, σ]
  have relabel (T : D → Table (Fin m) (Fin n) K) :
      (rows T).map (eval y) = ((rows T).map (eval x)).submatrix τ id := by
    ext i k
    rw [Matrix.submatrix_apply, eval_rows, eval_rows]
    rfl
  change toLex v ∈ probePivots (reading toLex) (U.map (axisChange x)) at pivot
  change toLex u ∈ probePivots (reading toLex) (U.map (axisChange x))
  rw [map_pivot b x] at pivot ⊢
  apply h.lower τ inv y (relabel _)
  · rw [target]
    rintro i ⟨a, eq, lt⟩
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      change Equiv.swap (u j) (v j) (i j) = v j
      rw [show i j = u j from eq j hj, Equiv.swap_apply_left]
    · have l : i a < u a := lt
      have d : u a ≤ v a := Nat.le_of_succ_le_succ (le a)
      change Equiv.swap (u a) (v a) (i a) < v a
      rw [Equiv.swap_apply_of_ne_of_ne l.ne (l.trans_le d).ne]
      exact l.trans_le d
  · rwa [target]

private def axisMatrix (x : Parameters m n → K) : Matrix (Positions m n) (Positions m n) K :=
  Matrix.of fun i j => ∏ a, x (a, i a, j a)

/-- The extra system of delta columns has full rank at the identity specialization. -/
private theorem injective_of_maximal {x : Parameters m n → K}
    (h : MaximalTests (rows (fun k : Positions m n => Pi.single k (1 : K))) x) :
    Function.Injective (axisChange x) := by
  let δ : Parameters m n → K := fun p => if p.2.1 = p.2.2 then 1 else 0
  have identity : axisMatrix δ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp [axisMatrix, δ]
    · rw [ite_eq_right h]
      obtain ⟨a, ha⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)
  let s := (Finset.univ : Finset (Lex (Positions m n)))
  let r : ↥s → Positions m n := fun i => ofLex i.val
  have atRows (y : Parameters m n → K) :
      rowTest ((rows (fun k : Positions m n => Pi.single k (1 : K))).map (eval y)) s id =
        (axisMatrix y).submatrix r id := by
    ext i k
    rw [rowTest, Matrix.submatrix_apply, eval_rows]
    change axisChange y (Pi.single k 1) (r i) = axisMatrix y (r i) k
    simp [axisChange, Pi.single_apply, axisMatrix]
  have best := h s id δ
  rw [atRows, atRows] at best
  let l : Positions m n → ↥s := fun i => ⟨toLex i, Finset.mem_univ _⟩
  have rev := ((axisMatrix δ).submatrix r id).rank_submatrix_le l id
  have same : ((axisMatrix δ).submatrix r id).submatrix l id = axisMatrix δ := rfl
  rw [same] at rev
  have full := rev.trans (best.trans ((axisMatrix x).rank_submatrix_le r id))
  rw [identity, Matrix.rank_one] at full
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact le_antisymm (Matrix.rank_le_card_width (axisMatrix x)) full

/-- One invertible product of axis changes over `B` makes the lexicographic
pivots of every space in the finite family coordinatewise downward closed. -/
theorem common_down {J : Type} [Finite J] (B : Subfield K) [Infinite B]
    (U : J → Submodule K (Table (Fin m) (Fin n) K)) :
    ∃ x : Parameters m n → K, (∀ a, x a ∈ B) ∧ Function.Injective (axisChange x) ∧
      ∀ j, Down positionIndex {i | toLex i ∈ probePivots (reading toLex) ((U j).map (axisChange x))} := by
  let b (j : J) := Module.finBasis K (U j)
  let D : Option J → Type
    | none => Positions m n
    | some j => Fin (finrank K (U j))
  let _ : ∀ j, Fintype (D j) := fun j => by cases j <;> simp only [D] <;> infer_instance
  let T : ∀ j, D j → Table (Fin m) (Fin n) K
    | none => fun i => Pi.single i 1
    | some j => fun k => (b j k).val
  obtain ⟨z, h⟩ := maximal_tests B (D := D) (fun j => rows (T j))
  let x : Parameters m n → K := fun a => z a
  exact ⟨x, fun a => (z a).property, injective_of_maximal (x := x) (h none),
    fun j => lower_pivot (b j) (x := x) (h (some j))⟩

#check common_down
#print axioms common_down
end SliceCore.Block.Joint
