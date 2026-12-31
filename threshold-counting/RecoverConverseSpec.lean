module

public import RecoverConverseCore

@[expose] public section

/-!
# Theorem 8, sharpness converse: the statement to be witnessed

`Spec r d γ D_R D_C W L₁ E₁ L₂ E₂` says that `W` has the two distinct decompositions
`L₁ + E₁` and `L₂ + E₂` required by the converse of Theorem 8: both low-rank parts have
rank exactly `r`, row-space distance exactly `D_R` and column-space distance exactly
`D_C`, and both error parts have at most `d` nonzeros in each row and at most `γ` in each
column.

`Spec.transpose` is the "transpose for `D_C ≤ 2γ`" step of the paper, and `Spec.toFin`
moves a witness built on convenient index types to `Fin s` and `Fin v`.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The conclusion of the converse, for one pair of index types. -/
structure Spec (r d γ DR DC : ℕ) (W L₁ E₁ L₂ E₂ : Matrix ι κ ℚ) : Prop where
  decomp₁ : W = L₁ + E₁
  decomp₂ : W = L₂ + E₂
  distinct : L₁ ≠ L₂
  rank₁ : L₁.rank = r
  rank₂ : L₂.rank = r
  rowDist₁ : ExactDistance (span ℚ (Set.range L₁.row)) DR
  colDist₁ : ExactDistance (span ℚ (Set.range L₁.col)) DC
  rowDist₂ : ExactDistance (span ℚ (Set.range L₂.row)) DR
  colDist₂ : ExactDistance (span ℚ (Set.range L₂.col)) DC
  rowSparse₁ : ∀ i, hammingNorm (E₁.row i) ≤ d
  colSparse₁ : ∀ j, hammingNorm (E₁.col j) ≤ γ
  rowSparse₂ : ∀ i, hammingNorm (E₂.row i) ≤ d
  colSparse₂ : ∀ j, hammingNorm (E₂.col j) ≤ γ

variable {r d γ DR DC : ℕ} {W L₁ E₁ L₂ E₂ : Matrix ι κ ℚ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposing a witness interchanges the two budgets and the two distances. -/
theorem Spec.transpose (h : Spec r d γ DR DC W L₁ E₁ L₂ E₂) :
    Spec r γ d DC DR Wᵀ L₁ᵀ E₁ᵀ L₂ᵀ E₂ᵀ where
  decomp₁ := by rw [h.decomp₁, Matrix.transpose_add]
  decomp₂ := by rw [h.decomp₂, Matrix.transpose_add]
  distinct := fun hx => h.distinct (Matrix.transpose_injective hx)
  rank₁ := (Matrix.rank_transpose _).trans h.rank₁
  rank₂ := (Matrix.rank_transpose _).trans h.rank₂
  rowDist₁ := h.colDist₁
  colDist₁ := h.rowDist₁
  rowDist₂ := h.colDist₂
  colDist₂ := h.rowDist₂
  rowSparse₁ := h.colSparse₁
  colSparse₁ := h.rowSparse₁
  rowSparse₂ := h.colSparse₂
  colSparse₂ := h.rowSparse₂

section Reindex

variable {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] in
private theorem span_row_submatrix (A : Matrix ι κ ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    span ℚ (Set.range (A.submatrix e f).row)
      = (span ℚ (Set.range A.row)).map (spreadMap f (fun _ => (1 : ℚ))) := by
  have hr : Set.range (A.submatrix e f).row
      = (spreadMap f (fun _ => (1 : ℚ))) '' (Set.range A.row) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨A.row (e i), ⟨e i, rfl⟩, by funext j; simp [Matrix.submatrix]⟩
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨e.symm i, by funext j; simp [Matrix.submatrix]⟩
  rw [hr, Submodule.span_image]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] in
private theorem span_col_submatrix (A : Matrix ι κ ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    span ℚ (Set.range (A.submatrix e f).col)
      = (span ℚ (Set.range A.col)).map (spreadMap e (fun _ => (1 : ℚ))) := by
  have hr : Set.range (A.submatrix e f).col
      = (spreadMap e (fun _ => (1 : ℚ))) '' (Set.range A.col) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨A.col (f j), ⟨f j, rfl⟩, by funext i; simp [Matrix.submatrix]⟩
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨f.symm j, by funext i; simp [Matrix.submatrix]⟩
  rw [hr, Submodule.span_image]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq κ'] in
private theorem hammingNorm_row_submatrix (A : Matrix ι κ ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) (i : ι') :
    hammingNorm ((A.submatrix e f).row i) = hammingNorm (A.row (e i)) := by
  have : (A.submatrix e f).row i = spreadMap f (fun _ => (1 : ℚ)) (A.row (e i)) := by
    funext j; simp [Matrix.submatrix]
  rw [this, hammingNorm_reindex f.bijective]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] in
private theorem hammingNorm_col_submatrix (A : Matrix ι κ ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) (j : κ') :
    hammingNorm ((A.submatrix e f).col j) = hammingNorm (A.col (f j)) := by
  have : (A.submatrix e f).col j = spreadMap e (fun _ => (1 : ℚ)) (A.col (f j)) := by
    funext i; simp [Matrix.submatrix]
  rw [this, hammingNorm_reindex e.bijective]

omit [DecidableEq ι'] [DecidableEq κ'] in
/-- Reindexing a witness along two bijections. -/
theorem Spec.reindex (h : Spec r d γ DR DC W L₁ E₁ L₂ E₂) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    Spec r d γ DR DC (W.submatrix e f) (L₁.submatrix e f) (E₁.submatrix e f)
      (L₂.submatrix e f) (E₂.submatrix e f) where
  decomp₁ := by rw [h.decomp₁]; rfl
  decomp₂ := by rw [h.decomp₂]; rfl
  distinct := by
    intro hx
    refine h.distinct ?_
    ext i j
    have := congrFun (congrFun hx (e.symm i)) (f.symm j)
    simpa [Matrix.submatrix] using this
  rank₁ := by rw [Matrix.rank_submatrix _ e f]; exact h.rank₁
  rank₂ := by rw [Matrix.rank_submatrix _ e f]; exact h.rank₂
  rowDist₁ := by rw [span_row_submatrix]; exact exactDistance_reindex f.bijective h.rowDist₁
  colDist₁ := by rw [span_col_submatrix]; exact exactDistance_reindex e.bijective h.colDist₁
  rowDist₂ := by rw [span_row_submatrix]; exact exactDistance_reindex f.bijective h.rowDist₂
  colDist₂ := by rw [span_col_submatrix]; exact exactDistance_reindex e.bijective h.colDist₂
  rowSparse₁ := fun i => by rw [hammingNorm_row_submatrix]; exact h.rowSparse₁ _
  colSparse₁ := fun j => by rw [hammingNorm_col_submatrix]; exact h.colSparse₁ _
  rowSparse₂ := fun i => by rw [hammingNorm_row_submatrix]; exact h.rowSparse₂ _
  colSparse₂ := fun j => by rw [hammingNorm_col_submatrix]; exact h.colSparse₂ _

end Reindex

/-- A witness on arbitrary finite index types gives a witness on `Fin s` and `Fin v`. -/
theorem Spec.toFin (h : Spec r d γ DR DC W L₁ E₁ L₂ E₂) :
    ∃ (s v : ℕ) (W' L₁' E₁' L₂' E₂' : Matrix (Fin s) (Fin v) ℚ),
      Spec r d γ DR DC W' L₁' E₁' L₂' E₂' := by
  classical
  refine ⟨Fintype.card ι, Fintype.card κ, _, _, _, _, _,
    h.reindex (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm⟩

end ThresholdCounting.RecoverConverse
