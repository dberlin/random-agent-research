module

public import RecoverConverseSpec

@[expose] public section

/-!
# Theorem 8, sharpness converse: matrices fibred over a base

A base matrix `A` on `Fin n` is blown up by repeating the coordinate `b` as often as the
fibre over `b` is large; the fibre sizes are the numbers of surviving coordinates of each
block, so the puncturing of the paper is built into the index types and no deletion step
is needed. A nonvanishing row weight `w` is allowed, which is how the second matrix of
the block construction doubles one row.

`rowSpace_bigMat` and `colSpace_bigMat` identify the two spaces of the big matrix as the
spreads of the spans of the *present* rows and columns of `A` (a block with an empty
fibre contributes nothing).
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {n : ℕ}

/-- The index set fibred over the base coordinates, with `c b` copies of `b`. -/
abbrev FibIx (c : Fin n → ℕ) : Type := Σ b : Fin n, Fin (c b)

/-- The fibre of the projection has the prescribed size. -/
theorem fibre_fst_card (c : Fin n → ℕ) (b : Fin n) :
    (fibre (Sigma.fst : FibIx c → Fin n) b).card = c b := by
  classical
  have himg : fibre (Sigma.fst : FibIx c → Fin n) b
      = Finset.univ.image (fun j : Fin (c b) => (⟨b, j⟩ : FibIx c)) := by
    ext p
    rcases p with ⟨b', j⟩
    simp only [mem_fibre, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨j', hj'⟩
      exact (congrArg Sigma.fst hj').symm
  rw [himg, Finset.card_image_of_injective _ sigma_mk_injective, Finset.card_univ,
    Fintype.card_fin]

/-- The base coordinates that survive. -/
def present (c : Fin n → ℕ) : Finset (Fin n) := {b | c b ≠ 0}

@[simp] theorem mem_present {c : Fin n → ℕ} {b : Fin n} : b ∈ present c ↔ c b ≠ 0 := by
  simp [present]

theorem range_fst (c : Fin n → ℕ) :
    Set.range (Sigma.fst : FibIx c → Fin n) = ↑(present c) := by
  ext b
  simp only [Set.mem_range, Finset.mem_coe, mem_present]
  constructor
  · rintro ⟨⟨b', j⟩, rfl⟩
    show c b' ≠ 0
    have hj : (j : ℕ) < c b' := j.2
    omega
  · intro hb
    exact ⟨⟨b, ⟨0, Nat.pos_of_ne_zero hb⟩⟩, rfl⟩

/-- The blown-up matrix. -/
def bigMat (A : Matrix (Fin n) (Fin n) ℚ) {c : Fin n → ℕ} (w : FibIx c → ℚ)
    (k : Fin n → ℕ) : Matrix (FibIx c) (FibIx k) ℚ :=
  Matrix.of fun i j => w i * A i.1 j.1

@[simp] theorem bigMat_apply (A : Matrix (Fin n) (Fin n) ℚ) {c : Fin n → ℕ} (w : FibIx c → ℚ)
    (k : Fin n → ℕ) (i : FibIx c) (j : FibIx k) :
    bigMat A w k i j = w i * A i.1 j.1 := rfl

/-- Rescaling the generators by nonzero scalars does not change the span. -/
theorem span_smul_range {α ι' : Type} (w : ι' → ℚ) (hw : ∀ i, w i ≠ 0) (g : ι' → (α → ℚ)) :
    span ℚ (Set.range fun i => w i • g i) = span ℚ (Set.range g) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have : g i = (w i)⁻¹ • (w i • g i) := by
      rw [smul_smul, inv_mul_cancel₀ (hw i), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {A : Matrix (Fin n) (Fin n) ℚ} {c k : Fin n → ℕ} {w : FibIx c → ℚ}

theorem colSpace_bigMat :
    span ℚ (Set.range (bigMat A w k).col)
      = (span ℚ (A.col '' (present k))).map (spreadMap Sigma.fst w) := by
  have hfun : (bigMat A w k).col
      = (spreadMap Sigma.fst w) ∘ A.col ∘ (Sigma.fst : FibIx k → Fin n) := rfl
  rw [hfun, Set.range_comp, Set.range_comp, range_fst, Submodule.span_image]

theorem rowSpace_bigMat (hw : ∀ i, w i ≠ 0) :
    span ℚ (Set.range (bigMat A w k).row)
      = (span ℚ (A.row '' (present c))).map (spreadMap Sigma.fst (fun _ => (1 : ℚ))) := by
  have hfun : (bigMat A w k).row
      = fun i : FibIx c => w i •
          ((spreadMap Sigma.fst (fun _ => (1 : ℚ))) ∘ A.row ∘ (Sigma.fst : FibIx c → Fin n)) i := by
    funext i j
    simp only [bigMat_apply, Pi.smul_apply, Function.comp_apply, spreadMap_apply,
      smul_eq_mul, Matrix.row_apply, one_mul]
  rw [hfun, span_smul_range w hw, Set.range_comp, Set.range_comp, range_fst,
    Submodule.span_image]


/-- The conclusion of the converse: a witness on some pair of dimensions. -/
def ConverseGoal (r d γ DR DC : ℕ) : Prop :=
  ∃ (s v : ℕ) (W L₁ E₁ L₂ E₂ : Matrix (Fin s) (Fin v) ℚ), Spec r d γ DR DC W L₁ E₁ L₂ E₂

/-! ### Outer products, for the error matrices -/

/-- A rank-one matrix. Both error matrices of the block construction are of this form. -/
def outer {ι κ : Type} (u : ι → ℚ) (v : κ → ℚ) : Matrix ι κ ℚ := Matrix.of fun i j => u i * v j

@[simp] theorem outer_apply {ι κ : Type} (u : ι → ℚ) (v : κ → ℚ) (i : ι) (j : κ) :
    outer u v i j = u i * v j := rfl

theorem hammingNorm_outer_row {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℚ) (v : κ → ℚ)
    (i : ι) : hammingNorm ((outer u v).row i) ≤ hammingNorm v := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun hv => hj (by simp [outer, hv])

theorem hammingNorm_outer_col {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℚ) (v : κ → ℚ)
    (j : κ) : hammingNorm ((outer u v).col j) ≤ hammingNorm u := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun hu => hi (by simp [outer, Matrix.col, hu])

theorem hammingNorm_neg_row {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (i : ι) :
    hammingNorm ((-A).row i) = hammingNorm (A.row i) := by
  refine le_antisymm (Finset.card_le_card fun j hj => ?_) (Finset.card_le_card fun j hj => ?_) <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢ <;>
    simpa using hj

theorem hammingNorm_neg_col {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (j : κ) :
    hammingNorm ((-A).col j) = hammingNorm (A.col j) := by
  refine le_antisymm (Finset.card_le_card fun i hi => ?_) (Finset.card_le_card fun i hi => ?_) <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢ <;>
    simpa [Matrix.col] using hi

/-- Two elements of a fibred index set agree as soon as their components do. -/
theorem fibIx_ext {k : Fin n → ℕ} {x y : FibIx k} (h1 : x.1 = y.1)
    (h2 : (x.2 : ℕ) = (y.2 : ℕ)) : x = y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  cases h1
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext h2

/-! ### The rank and the two distances of a fibred matrix -/

variable {U : Submodule ℚ (Fin n → ℚ)} {B : Finset (Fin n)} {DR DC mR mC rk : ℕ}

/-- Everything the converse needs about one fibred matrix. The base space `U` is the row
space and the column space of the base matrix (restricted to the present coordinates);
`B` is the set of blocks carrying a minimum-weight word. -/
theorem bigMat_facts (hw : ∀ i, w i ≠ 0)
    (hrowU : span ℚ (A.row '' (present c)) = U)
    (hcolU : span ℚ (A.col '' (present k)) = U)
    (hmin : ∀ z ∈ U, z ≠ 0 → B.card ≤ hammingNorm z)
    (hwit : ∃ z ∈ U, supp z = B)
    (hkk : ∀ b, k b ≤ mC) (hkout : ∀ b ∉ B, k b = mC) (hksum : ∑ b ∈ B, k b = DR)
    (hDR : 1 ≤ DR)
    (hcc : ∀ b, c b ≤ mR) (hcout : ∀ b ∉ B, c b = mR) (hcsum : ∑ b ∈ B, c b = DC)
    (hDC : 1 ≤ DC) (hrank : finrank ℚ U = rk) :
    (bigMat A w k).rank = rk ∧
      ExactDistance (span ℚ (Set.range (bigMat A w k).row)) DR ∧
      ExactDistance (span ℚ (Set.range (bigMat A w k).col)) DC := by
  have hkk' : ∀ b, (fibre (Sigma.fst : FibIx k → Fin n) b).card ≤ mC := by
    intro b; rw [fibre_fst_card]; exact hkk b
  have hkout' : ∀ b ∉ B, (fibre (Sigma.fst : FibIx k → Fin n) b).card = mC := by
    intro b hb; rw [fibre_fst_card]; exact hkout b hb
  have hksum' : ∑ b ∈ B, (fibre (Sigma.fst : FibIx k → Fin n) b).card = DR := by
    rw [Finset.sum_congr rfl fun b _ => fibre_fst_card k b]; exact hksum
  have hcc' : ∀ b, (fibre (Sigma.fst : FibIx c → Fin n) b).card ≤ mR := by
    intro b; rw [fibre_fst_card]; exact hcc b
  have hcout' : ∀ b ∉ B, (fibre (Sigma.fst : FibIx c → Fin n) b).card = mR := by
    intro b hb; rw [fibre_fst_card]; exact hcout b hb
  have hcsum' : ∑ b ∈ B, (fibre (Sigma.fst : FibIx c → Fin n) b).card = DC := by
    rw [Finset.sum_congr rfl fun b _ => fibre_fst_card c b]; exact hcsum
  have hker : ∀ z ∈ U, spreadMap (Sigma.fst : FibIx c → Fin n) w z = 0 → z = 0 := by
    intro z hz hzero
    by_contra hne
    exact spreadMap_ne_zero hw hmin hcc' hcout' hcsum' hDC z hz hne hzero
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols, colSpace_bigMat, hcolU, finrank_map_spreadMap hker,
      hrank]
  · rw [rowSpace_bigMat hw, hrowU]
    exact exactDistance_map (fun _ => one_ne_zero) hmin hwit hkk' hkout' hksum' hDR
  · rw [colSpace_bigMat, hcolU]
    exact exactDistance_map hw hmin hwit hcc' hcout' hcsum' hDC

end ThresholdCounting.RecoverConverse
