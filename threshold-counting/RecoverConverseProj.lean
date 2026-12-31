module

public import RecoverConverseSpace
public import RecoverConverseFibre

@[expose] public section

/-!
# Theorem 8, sharpness converse: the projector construction

The paper, for all pairs outside the two regimes (so `D_R ≤ 2d(r+1)` and
`D_C ≤ 2γ(r+1)`): with `U` the `2γ × 2d` all-ones matrix, `L₁ = P ⊗ U`,
`L₂ = (P - I) ⊗ U`, where `P` is the projector of `RecoverConverseSpace`. Their
difference is `I ⊗ U`; splitting its diagonal blocks into complementary checkerboards
`C₁, C₂`, each with `d` ones per row and `γ` per column, gives
`W = L₁ - C₁ = L₂ + C₂`. The puncturing ("delete `2d(r+1) - D_R` columns and
`2γ(r+1) - D_C` rows inside the `r+1` chosen blocks, avoiding a reserved entry") is built
into the fibre sizes `pk`, `pc`: the chosen blocks are the first `r+1`, the fibre sizes
there are `min (2d) (D_R - 2d b)`, and the reserved entry is the surviving first
coordinate of the first block.

The rank here is `r + 1`, so the base dimension is `2 (r + 1)`.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

/-! ### Fibre sizes -/

/-- Greedy filling: `∑_{i<N} min m (D - m i) = min D (m N)`. -/
theorem sum_range_min_sub (m D : ℕ) :
    ∀ N, ∑ i ∈ Finset.range N, min m (D - m * i) = min D (m * N)
  | 0 => by simp
  | (N + 1) => by
    rw [Finset.sum_range_succ, sum_range_min_sub m D N]
    have h : m * (N + 1) = m * N + m := by ring
    omega

/-- The `r + 2` chosen blocks (the rank is `r + 1`). -/
def pB (r : ℕ) : Finset (Fin (2 * (r + 1))) :=
  Finset.map (Fin.castLEEmb (show r + 2 ≤ 2 * (r + 1) by omega)) Finset.univ

theorem mem_pB {r : ℕ} {b : Fin (2 * (r + 1))} : b ∈ pB r ↔ (b : ℕ) ≤ r + 1 := by
  constructor
  · intro hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hb
    have := i.2
    simpa [Fin.castLEEmb] using Nat.lt_succ_iff.mp this
  · intro hb
    exact Finset.mem_map.mpr ⟨⟨b, by omega⟩, Finset.mem_univ _, by ext; simp [Fin.castLEEmb]⟩

theorem card_pB (r : ℕ) : (pB r).card = r + 2 := by
  rw [pB, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The surviving columns of each block. -/
def pk (r d DR : ℕ) : Fin (2 * (r + 1)) → ℕ :=
  fun b => if (b : ℕ) ≤ r + 1 then min (2 * d) (DR - 2 * d * (b : ℕ)) else 2 * d

theorem pk_le {r d DR : ℕ} (b : Fin (2 * (r + 1))) : pk r d DR b ≤ 2 * d := by
  unfold pk; split <;> omega

theorem pk_out {r d DR : ℕ} (b : Fin (2 * (r + 1))) (hb : b ∉ pB r) : pk r d DR b = 2 * d := by
  have : ¬ ((b : ℕ) ≤ r + 1) := fun h => hb (mem_pB.mpr h)
  unfold pk
  simp [this]

theorem pk_sum {r d DR : ℕ} (hDR : DR ≤ 2 * d * (r + 2)) :
    ∑ b ∈ pB r, pk r d DR b = DR := by
  rw [pB, Finset.sum_map]
  have hcongr : ∀ i : Fin (r + 2),
      pk r d DR ((Fin.castLEEmb (show r + 2 ≤ 2 * (r + 1) by omega)) i)
        = min (2 * d) (DR - 2 * d * (i : ℕ)) := by
    intro i
    have hi : (i : ℕ) ≤ r + 1 := Nat.lt_succ_iff.mp i.2
    unfold pk
    simp [Fin.castLEEmb, hi]
  rw [Finset.sum_congr rfl fun i _ => hcongr i,
    Fin.sum_univ_eq_sum_range (fun i => min (2 * d) (DR - 2 * d * i)) (r + 2),
    sum_range_min_sub]
  omega

theorem pk_zero {r d DR : ℕ} (hd : 1 ≤ d) (hDR : 1 ≤ DR) :
    0 < pk r d DR ⟨0, by omega⟩ := by
  unfold pk
  simp
  omega

/-- The blocks that keep at least one column. -/
theorem pk_present {r d DR : ℕ} (hd : 1 ≤ d) (hDR : 1 ≤ DR) :
    r + 2 ≤ (present (pk r d DR)).card + 1 := by
  classical
  have hsub : (present (pk r d DR))ᶜ ⊆ (pB r).erase ⟨0, by omega⟩ := by
    intro b hb
    simp only [Finset.mem_compl, mem_present, not_not] at hb
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hb0
      rw [hb0] at hb
      have := pk_zero (r := r) (d := d) (DR := DR) hd hDR
      omega
    · by_contra hmem
      rw [pk_out b hmem] at hb
      omega
  have hcard : (present (pk r d DR))ᶜ.card ≤ r + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((pB r).erase ⟨0, by omega⟩).card ≤ (pB r).card - 1 := by
      rw [Finset.card_erase_of_mem (mem_pB.mpr (by simp))]
    rw [card_pB] at h2
    omega
  have hall : (present (pk r d DR)).card + (present (pk r d DR))ᶜ.card = 2 * (r + 1) := by
    simp
  omega

/-! ### The matrices -/

variable (r d γ DR DC : ℕ)

/-- The low-rank part given by the projector. -/
noncomputable def pL₁ : Matrix (FibIx (pk r γ DC)) (FibIx (pk r d DR)) ℚ :=
  bigMat (basePr (r := r + 1)) (fun _ => (1 : ℚ)) (pk r d DR)

/-- The low-rank part given by the complementary projector. -/
noncomputable def pL₂ : Matrix (FibIx (pk r γ DC)) (FibIx (pk r d DR)) ℚ :=
  bigMat (basePr (r := r + 1) - 1) (fun _ => (1 : ℚ)) (pk r d DR)

/-- The two complementary checkerboards inside the diagonal blocks. -/
def pChk (par : ℕ) : Matrix (FibIx (pk r γ DC)) (FibIx (pk r d DR)) ℚ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ ((i.2 : ℕ) + (j.2 : ℕ)) % 2 = par then 1 else 0

/-- The common observation. -/
noncomputable def pW : Matrix (FibIx (pk r γ DC)) (FibIx (pk r d DR)) ℚ :=
  pL₁ r d γ DR DC + -pChk r d γ DR DC 0

variable {r d γ DR DC}

theorem pW_eq₂ : pW r d γ DR DC = pL₂ r d γ DR DC + pChk r d γ DR DC 1 := by
  ext i j
  by_cases hij : i.1 = j.1
  · by_cases hpar : ((i.2 : ℕ) + (j.2 : ℕ)) % 2 = 0
    · have hpar' : ¬ (((i.2 : ℕ) + (j.2 : ℕ)) % 2 = 1) := by omega
      simp [pW, pL₁, pL₂, pChk, bigMat, hij, hpar, Matrix.one_apply]
      ring
    · have hpar' : ((i.2 : ℕ) + (j.2 : ℕ)) % 2 = 1 := by omega
      simp [pW, pL₁, pL₂, pChk, bigMat, hij, hpar', Matrix.one_apply]
  · simp [pW, pL₁, pL₂, pChk, bigMat, hij, Matrix.one_apply]

theorem pL_ne (hd : 1 ≤ d) (hγ : 1 ≤ γ) (hDR : 1 ≤ DR) (hDC : 1 ≤ DC) :
    pL₁ r d γ DR DC ≠ pL₂ r d γ DR DC := by
  intro h
  have := congrFun (congrFun h ⟨⟨0, by omega⟩, ⟨0, pk_zero hγ hDC⟩⟩)
    (⟨⟨0, by omega⟩, ⟨0, pk_zero hd hDR⟩⟩ : FibIx (pk r d DR))
  simp [pL₁, pL₂, bigMat, Matrix.one_apply] at this
  linarith

/-! ### Sparsity of the checkerboards -/

theorem hammingNorm_pChk_row (_hd : 1 ≤ d) (par : ℕ) (i : FibIx (pk r γ DC)) :
    hammingNorm ((pChk r d γ DR DC par).row i) ≤ d := by
  have hsub : ({j | (pChk r d γ DR DC par).row i j ≠ 0} : Finset (FibIx (pk r d DR))).card
      ≤ (Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j.2 : ℕ) / 2) ?_ ?_
    · intro j hj
      have hlt : (j.2 : ℕ) < pk r d DR j.1 := j.2.2
      have hle : pk r d DR j.1 ≤ 2 * d := pk_le j.1
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      have hcx : x.1 = i.1 ∧ ((i.2 : ℕ) + (x.2 : ℕ)) % 2 = par := by
        by_contra hc
        simp [pChk, Matrix.row, eq_comm] at hx
        tauto
      have hcy : y.1 = i.1 ∧ ((i.2 : ℕ) + (y.2 : ℕ)) % 2 = par := by
        by_contra hc
        simp [pChk, Matrix.row, eq_comm] at hy
        tauto
      simp only at hxy
      have h1 := hcx.2
      have h2 := hcy.2
      exact fibIx_ext (hcx.1.trans hcy.1.symm) (by omega)
  rw [show hammingNorm ((pChk r d γ DR DC par).row i)
    = ({j | (pChk r d γ DR DC par).row i j ≠ 0} : Finset (FibIx (pk r d DR))).card from rfl]
  simpa using hsub

theorem hammingNorm_pChk_col (_hγ : 1 ≤ γ) (par : ℕ) (j : FibIx (pk r d DR)) :
    hammingNorm ((pChk r d γ DR DC par).col j) ≤ γ := by
  have hsub : ({i | (pChk r d γ DR DC par).col j i ≠ 0} : Finset (FibIx (pk r γ DC))).card
      ≤ (Finset.range γ).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i.2 : ℕ) / 2) ?_ ?_
    · intro i hi
      have hlt : (i.2 : ℕ) < pk r γ DC i.1 := i.2.2
      have hle : pk r γ DC i.1 ≤ 2 * γ := pk_le i.1
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      have hcx : x.1 = j.1 ∧ ((x.2 : ℕ) + (j.2 : ℕ)) % 2 = par := by
        by_contra hc
        simp [pChk, Matrix.col] at hx
        tauto
      have hcy : y.1 = j.1 ∧ ((y.2 : ℕ) + (j.2 : ℕ)) % 2 = par := by
        by_contra hc
        simp [pChk, Matrix.col] at hy
        tauto
      simp only at hxy
      have h1 := hcx.2
      have h2 := hcy.2
      exact fibIx_ext (hcx.1.trans hcy.1.symm) (by omega)
  rw [show hammingNorm ((pChk r d γ DR DC par).col j)
    = ({i | (pChk r d γ DR DC par).col j i ≠ 0} : Finset (FibIx (pk r γ DC))).card from rfl]
  simpa using hsub

/-! ### The witness -/

/-- Keep the fibre indices explicit so their cardinalities can be recovered. -/
theorem proj_spec (hd : 1 ≤ d) (hγ : 1 ≤ γ) (hDR1 : 1 ≤ DR) (hDC1 : 1 ≤ DC)
    (hDR : DR ≤ 2 * d * (r + 2)) (hDC : DC ≤ 2 * γ * (r + 2)) :
    Spec (r + 1) d γ DR DC (pW r d γ DR DC) (pL₁ r d γ DR DC) (-pChk r d γ DR DC 0)
      (pL₂ r d γ DR DC) (pChk r d γ DR DC 1) := by
  have hQk : r + 1 + 1 ≤ (present (pk r d DR)).card + 1 := pk_present hd hDR1
  have hQc : r + 1 + 1 ≤ (present (pk r γ DC)).card + 1 := pk_present hγ hDC1
  have hBcard : (pB r).card = (r + 1) + 1 := card_pB r
  -- minimum weights and witnesses of the two codes
  have hminS : ∀ z ∈ codeS (r + 1), z ≠ 0 → (pB r).card ≤ hammingNorm z := by
    intro z hz h0
    rw [hBcard]
    exact codeS_min hz h0
  have hminT : ∀ z ∈ codeT (r + 1), z ≠ 0 → (pB r).card ≤ hammingNorm z := by
    intro z hz h0
    rw [hBcard]
    exact codeT_min hz h0
  have hwitS : ∃ z ∈ codeS (r + 1), supp z = pB r := codeS_supp hBcard
  have hwitT : ∃ z ∈ codeT (r + 1), supp z = pB r := codeT_supp hBcard
  -- the four spaces
  have h1 := bigMat_facts (A := basePr (r := r + 1)) (c := pk r γ DC) (k := pk r d DR)
    (w := fun _ => (1 : ℚ)) (U := codeS (r + 1)) (B := pB r) (mR := 2 * γ) (mC := 2 * d)
    (DR := DR) (DC := DC) (rk := r + 1) (fun _ => one_ne_zero)
    (span_row_basePr hQc) (span_col_basePr hQk) hminS hwitS
    (fun b => pk_le b) (fun b hb => pk_out b hb) (pk_sum hDR) hDR1
    (fun b => pk_le b) (fun b hb => pk_out b hb) (pk_sum hDC) hDC1 (finrank_codeS)
  have h2 := bigMat_facts (A := basePr (r := r + 1) - 1) (c := pk r γ DC) (k := pk r d DR)
    (w := fun _ => (1 : ℚ)) (U := codeT (r + 1)) (B := pB r) (mR := 2 * γ) (mC := 2 * d)
    (DR := DR) (DC := DC) (rk := r + 1) (fun _ => one_ne_zero)
    (span_row_basePr_sub_one hQc) (span_col_basePr_sub_one hQk) hminT hwitT
    (fun b => pk_le b) (fun b hb => pk_out b hb) (pk_sum hDR) hDR1
    (fun b => pk_le b) (fun b hb => pk_out b hb) (pk_sum hDC) hDC1 (finrank_codeT)
  obtain ⟨h1r, h1row, h1col⟩ := h1
  obtain ⟨h2r, h2row, h2col⟩ := h2
  exact
    { decomp₁ := rfl
      decomp₂ := pW_eq₂
      distinct := pL_ne hd hγ hDR1 hDC1
      rank₁ := h1r
      rank₂ := h2r
      rowDist₁ := h1row
      colDist₁ := h1col
      rowDist₂ := h2row
      colDist₂ := h2col
      rowSparse₁ := fun i => by
        rw [hammingNorm_neg_row]
        exact hammingNorm_pChk_row hd 0 i
      colSparse₁ := fun j => by
        rw [hammingNorm_neg_col]
        exact hammingNorm_pChk_col hγ 0 j
      rowSparse₂ := fun i => hammingNorm_pChk_row hd 1 i
      colSparse₂ := fun j => hammingNorm_pChk_col hγ 1 j }

theorem proj_case (hd : 1 ≤ d) (hγ : 1 ≤ γ) (hDR1 : 1 ≤ DR) (hDC1 : 1 ≤ DC)
    (hDR : DR ≤ 2 * d * (r + 2)) (hDC : DC ≤ 2 * γ * (r + 2)) :
    ConverseGoal (r + 1) d γ DR DC :=
  (proj_spec hd hγ hDR1 hDC1 hDR hDC).toFin

end ThresholdCounting.RecoverConverse
