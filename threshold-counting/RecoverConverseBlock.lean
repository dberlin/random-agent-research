module

public import RecoverConverseFibre

@[expose] public section

/-!
# Theorem 8, sharpness converse: the block construction (`D_R ≤ 2d`)

The paper: "If `D_R ≤ 2d`, use `r` disjoint diagonal all-ones blocks of height `D_C` and
width `D_R`, zero elsewhere. In a second matrix double one row in the first block. Both
have rank `r` and the prescribed distances, since each space has a basis with disjoint
full block supports. On the changed row use entries of the first matrix on one part of
the block and of the second on the other, splitting the width into two parts of size at
most `d` each. This gives a common observation with at most one error per column."

Here the base matrix is the identity on `Fin (r+1)` and the blocks are its fibres: all
fibres have the full size, so no puncturing happens. The doubled row is the row weight
`bWt`, equal to `2` at one index and `1` elsewhere.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

/-- `DC + 1` rows in each of the `r + 1` blocks. -/
def bRow (r DC : ℕ) : Fin (r + 1) → ℕ := fun _ => DC + 1

/-- `DR + 1` columns in each of the `r + 1` blocks. -/
def bCol (r DR : ℕ) : Fin (r + 1) → ℕ := fun _ => DR + 1

/-- The row whose entries are doubled. -/
def bI0 (r DC : ℕ) : FibIx (bRow r DC) := ⟨0, ⟨0, by simp [bRow]⟩⟩

@[simp] theorem bI0_fst (r DC : ℕ) : (bI0 r DC).1 = 0 := rfl

/-- The row weight: the first row of the first block is doubled. -/
def bWt (r DC : ℕ) : FibIx (bRow r DC) → ℚ := fun i => if i = bI0 r DC then 2 else 1

theorem bWt_ne_zero (r DC : ℕ) (i : FibIx (bRow r DC)) : bWt r DC i ≠ 0 := by
  unfold bWt
  split <;> norm_num

/-- First low-rank part: the disjoint all-ones blocks. -/
def bL₁ (r DR DC : ℕ) : Matrix (FibIx (bRow r DC)) (FibIx (bCol r DR)) ℚ :=
  bigMat 1 (fun _ => (1 : ℚ)) (bCol r DR)

/-- Second low-rank part: the same, with one row doubled. -/
def bL₂ (r DR DC : ℕ) : Matrix (FibIx (bRow r DC)) (FibIx (bCol r DR)) ℚ :=
  bigMat 1 (bWt r DC) (bCol r DR)

/-- The part of the doubled row where the observation follows the second matrix. -/
def bV₁ (r d DR : ℕ) : FibIx (bCol r DR) → ℚ := fun j => if j.1 = 0 ∧ d ≤ (j.2 : ℕ) then 1 else 0

/-- Its complement inside the block. -/
def bV₂ (r d DR : ℕ) : FibIx (bCol r DR) → ℚ := fun j => if j.1 = 0 ∧ (j.2 : ℕ) < d then 1 else 0

/-- The indicator of the doubled row. -/
def bU₁ (r DC : ℕ) : FibIx (bRow r DC) → ℚ := fun i => if i = bI0 r DC then 1 else 0

/-- Its negative. -/
def bU₂ (r DC : ℕ) : FibIx (bRow r DC) → ℚ := fun i => if i = bI0 r DC then -1 else 0

/-- First error matrix. -/
def bE₁ (r d DR DC : ℕ) : Matrix (FibIx (bRow r DC)) (FibIx (bCol r DR)) ℚ :=
  outer (bU₁ r DC) (bV₁ r d DR)

/-- Second error matrix. -/
def bE₂ (r d DR DC : ℕ) : Matrix (FibIx (bRow r DC)) (FibIx (bCol r DR)) ℚ :=
  outer (bU₂ r DC) (bV₂ r d DR)

/-- The common observation. -/
def bW (r d DR DC : ℕ) : Matrix (FibIx (bRow r DC)) (FibIx (bCol r DR)) ℚ :=
  bL₁ r DR DC + bE₁ r d DR DC

variable {r d DR DC : ℕ}

theorem bW_eq₂ : bW r d DR DC = bL₂ r DR DC + bE₂ r d DR DC := by
  ext i j
  by_cases hi : i = bI0 r DC
  · subst hi
    by_cases hj : j.1 = 0
    · by_cases hd : d ≤ (j.2 : ℕ)
      · simp [bW, bL₁, bL₂, bE₁, bE₂, bU₁, bU₂, bV₁, bV₂, bWt, bigMat, outer, Matrix.one_apply,
          hj, hd, show ¬ ((j.2 : ℕ) < d) by omega]
        norm_num
      · simp [bW, bL₁, bL₂, bE₁, bE₂, bU₁, bU₂, bV₁, bV₂, bWt, bigMat, outer, Matrix.one_apply,
          hj, hd, show (j.2 : ℕ) < d by omega]
        norm_num
    · simp [bW, bL₁, bL₂, bE₁, bE₂, bU₁, bU₂, bV₁, bV₂, bWt, bigMat, outer, Matrix.one_apply,
        hj, Ne.symm hj]
  · simp [bW, bL₁, bL₂, bE₁, bE₂, bU₁, bU₂, bV₁, bV₂, bWt, bigMat, outer, hi]

theorem bL_ne : bL₁ r DR DC ≠ bL₂ r DR DC := by
  intro h
  have := congrFun (congrFun h (bI0 r DC)) ⟨0, ⟨0, by simp [bCol]⟩⟩
  simp [bL₁, bL₂, bigMat, bWt, Matrix.one_apply] at this

/-! ### The base matrix is the identity -/

theorem present_const (r N : ℕ) : present (fun _ : Fin (r + 1) => N + 1) = Finset.univ := by
  ext b
  simp

theorem span_col_one (r : ℕ) :
    span ℚ ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).col ''
      ↑(Finset.univ : Finset (Fin (r + 1)))) = ⊤ := by
  rw [Finset.coe_univ, Set.image_univ, ← Matrix.range_mulVecLin, Matrix.mulVecLin_one,
    LinearMap.range_id]

theorem span_row_one (r : ℕ) :
    span ℚ ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).row ''
      ↑(Finset.univ : Finset (Fin (r + 1)))) = ⊤ := by
  have h : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).row
      = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).col := by
    rw [Matrix.col, Matrix.transpose_one]
    rfl
  rw [h, span_col_one]

theorem top_min (z : Fin (r + 1) → ℚ) (_ : z ∈ (⊤ : Submodule ℚ (Fin (r + 1) → ℚ))) (hz : z ≠ 0) :
    ({0} : Finset (Fin (r + 1))).card ≤ hammingNorm z := by
  rw [Finset.card_singleton]
  exact hammingNorm_pos_iff.mpr hz

theorem top_wit : ∃ z ∈ (⊤ : Submodule ℚ (Fin (r + 1) → ℚ)),
    supp z = ({0} : Finset (Fin (r + 1))) := by
  refine ⟨Pi.single 0 1, Submodule.mem_top, ?_⟩
  ext b
  simp [Pi.single_apply]

theorem finrank_top_fin : finrank ℚ ↥(⊤ : Submodule ℚ (Fin (r + 1) → ℚ)) = r + 1 := by
  rw [finrank_top]
  simp

/-! ### The error matrices are sparse -/

theorem hammingNorm_bU₁ : hammingNorm (bU₁ r DC) = 1 := by
  have h : ({i | bU₁ r DC i ≠ 0} : Finset (FibIx (bRow r DC))) = {bI0 r DC} := by
    ext i
    by_cases hb : i = bI0 r DC <;> simp [bU₁, hb]
  rw [show hammingNorm (bU₁ r DC) = ({i | bU₁ r DC i ≠ 0} : Finset (FibIx (bRow r DC))).card
    from rfl, h, Finset.card_singleton]

theorem hammingNorm_bU₂ : hammingNorm (bU₂ r DC) = 1 := by
  have h : ({i | bU₂ r DC i ≠ 0} : Finset (FibIx (bRow r DC))) = {bI0 r DC} := by
    ext i
    by_cases hb : i = bI0 r DC <;> simp [bU₂, hb]
  rw [show hammingNorm (bU₂ r DC) = ({i | bU₂ r DC i ≠ 0} : Finset (FibIx (bRow r DC))).card
    from rfl, h, Finset.card_singleton]

private theorem fib_ext {n : ℕ} {k : Fin n → ℕ} {x y : FibIx k} (h1 : x.1 = y.1)
    (h2 : (x.2 : ℕ) = (y.2 : ℕ)) : x = y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  cases h1
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext h2

theorem hammingNorm_bV₁ (hDR : DR + 1 ≤ 2 * d) : hammingNorm (bV₁ r d DR) ≤ d := by
  have hsub : ({j | bV₁ r d DR j ≠ 0} : Finset (FibIx (bCol r DR))).card
      ≤ (Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j.2 : ℕ) - d) ?_ ?_
    · intro j hj
      have hcond : j.1 = 0 ∧ d ≤ (j.2 : ℕ) := by
        by_contra hc
        simp [bV₁, hc] at hj
      have hlt : (j.2 : ℕ) < DR + 1 := j.2.2
      have h2 := hcond.2
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      have hcx : x.1 = 0 ∧ d ≤ (x.2 : ℕ) := by
        by_contra hc
        simp [bV₁, hc] at hx
      have hcy : y.1 = 0 ∧ d ≤ (y.2 : ℕ) := by
        by_contra hc
        simp [bV₁, hc] at hy
      simp only at hxy
      have h1 := hcx.2
      have h2 := hcy.2
      exact fib_ext (hcx.1.trans hcy.1.symm) (by omega)
  rw [show hammingNorm (bV₁ r d DR) = ({j | bV₁ r d DR j ≠ 0} :
    Finset (FibIx (bCol r DR))).card from rfl]
  simpa using hsub

theorem hammingNorm_bV₂ : hammingNorm (bV₂ r d DR) ≤ d := by
  have hsub : ({j | bV₂ r d DR j ≠ 0} : Finset (FibIx (bCol r DR))).card
      ≤ (Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j.2 : ℕ)) ?_ ?_
    · intro j hj
      have hcond : j.1 = 0 ∧ (j.2 : ℕ) < d := by
        by_contra hc
        simp [bV₂, hc] at hj
      simp only [Finset.mem_coe, Finset.mem_range]
      exact hcond.2
    · intro x hx y hy hxy
      have hcx : x.1 = 0 ∧ (x.2 : ℕ) < d := by
        by_contra hc
        simp [bV₂, hc] at hx
      have hcy : y.1 = 0 ∧ (y.2 : ℕ) < d := by
        by_contra hc
        simp [bV₂, hc] at hy
      simp only at hxy
      exact fib_ext (hcx.1.trans hcy.1.symm) hxy
  rw [show hammingNorm (bV₂ r d DR) = ({j | bV₂ r d DR j ≠ 0} :
    Finset (FibIx (bCol r DR))).card from rfl]
  simpa using hsub

/-! ### The witness -/

theorem block_case (γ : ℕ) (hγ : 1 ≤ γ) (hDR : DR + 1 ≤ 2 * d) :
    ConverseGoal (r + 1) d γ (DR + 1) (DC + 1) := by
  have hrowU : span ℚ ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).row '' (present (bRow r DC)))
      = ⊤ := by
    rw [show present (bRow r DC) = Finset.univ from present_const r DC]
    exact span_row_one r
  have hcolU : span ℚ ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ).col '' (present (bCol r DR)))
      = ⊤ := by
    rw [show present (bCol r DR) = Finset.univ from present_const r DR]
    exact span_col_one r
  have hmain : ∀ w : FibIx (bRow r DC) → ℚ, (∀ i, w i ≠ 0) →
      (bigMat 1 w (bCol r DR)).rank = r + 1 ∧
        ExactDistance (span ℚ (Set.range (bigMat 1 w (bCol r DR)).row)) (DR + 1) ∧
        ExactDistance (span ℚ (Set.range (bigMat 1 w (bCol r DR)).col)) (DC + 1) := by
    intro w hw
    exact bigMat_facts (B := ({0} : Finset (Fin (r + 1)))) (mR := DC + 1) (mC := DR + 1)
      hw hrowU hcolU top_min top_wit (fun _ => le_rfl) (fun _ _ => rfl) (by simp [bCol])
      (by omega) (fun _ => le_rfl) (fun _ _ => rfl) (by simp [bRow]) (by omega) finrank_top_fin
  obtain ⟨h1r, h1row, h1col⟩ := hmain (fun _ => (1 : ℚ)) (fun _ => one_ne_zero)
  obtain ⟨h2r, h2row, h2col⟩ := hmain (bWt r DC) (bWt_ne_zero r DC)
  refine Spec.toFin (W := bW r d DR DC) (L₁ := bL₁ r DR DC) (E₁ := bE₁ r d DR DC)
    (L₂ := bL₂ r DR DC) (E₂ := bE₂ r d DR DC) ?_
  exact
    { decomp₁ := rfl
      decomp₂ := bW_eq₂
      distinct := bL_ne
      rank₁ := h1r
      rank₂ := h2r
      rowDist₁ := h1row
      colDist₁ := h1col
      rowDist₂ := h2row
      colDist₂ := h2col
      rowSparse₁ := fun i => le_trans (hammingNorm_outer_row _ _ i) (hammingNorm_bV₁ hDR)
      colSparse₁ := fun j =>
        le_trans (hammingNorm_outer_col _ _ j) (le_of_eq hammingNorm_bU₁ |>.trans hγ)
      rowSparse₂ := fun i => le_trans (hammingNorm_outer_row _ _ i) hammingNorm_bV₂
      colSparse₂ := fun j =>
        le_trans (hammingNorm_outer_col _ _ j) (le_of_eq hammingNorm_bU₂ |>.trans hγ) }

end ThresholdCounting.RecoverConverse
