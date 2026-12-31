module

public import RecoverConverseBlock
public import RecoverConverseProj

@[expose] public section

/-!
# Theorem 8, sharpness converse

"Conversely, for every `r, d, γ ≥ 1` and every pair of positive integers `D_R, D_C`
satisfying neither @recover-columns nor @recover-rows, there are dimensions and a
rational `W` with two distinct decompositions of rank exactly `r`, both with exactly
those distances and within both error bounds."

`sharp_converse` is that statement. The two regimes of Theorem 8 are
`2d < D_R ∧ 2γ(r+1) < D_C` (`recover-columns`) and `2γ < D_C ∧ 2d(r+1) < D_R`
(`recover-rows`); the hypotheses below are their negations.

The three cases are the paper's: `D_R ≤ 2d` (block construction), `D_C ≤ 2γ` (the same
transposed), and otherwise `D_R ≤ 2d(r+1)` and `D_C ≤ 2γ(r+1)`, where the projector
construction applies.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

theorem ConverseGoal.transpose {r d γ DR DC : ℕ} (h : ConverseGoal r γ d DC DR) :
    ConverseGoal r d γ DR DC := by
  obtain ⟨s, v, W, L₁, E₁, L₂, E₂, hspec⟩ := h
  exact ⟨v, s, Wᵀ, L₁ᵀ, E₁ᵀ, L₂ᵀ, E₂ᵀ, hspec.transpose⟩

/-- The converse of Theorem 8, packaged. -/
theorem converseGoal_of {r d γ DR DC : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ)
    (hDR : 1 ≤ DR) (hDC : 1 ≤ DC)
    (hcols : ¬ (2 * d < DR ∧ 2 * γ * (r + 1) < DC))
    (hrows : ¬ (2 * γ < DC ∧ 2 * d * (r + 1) < DR)) :
    ConverseGoal r d γ DR DC := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  by_cases hDRd : DR ≤ 2 * d
  · obtain ⟨DR', rfl⟩ : ∃ DR', DR = DR' + 1 := ⟨DR - 1, by omega⟩
    obtain ⟨DC', rfl⟩ : ∃ DC', DC = DC' + 1 := ⟨DC - 1, by omega⟩
    exact block_case γ hγ hDRd
  · by_cases hDCγ : DC ≤ 2 * γ
    · refine ConverseGoal.transpose ?_
      obtain ⟨DR', rfl⟩ : ∃ DR', DR = DR' + 1 := ⟨DR - 1, by omega⟩
      obtain ⟨DC', rfl⟩ : ∃ DC', DC = DC' + 1 := ⟨DC - 1, by omega⟩
      exact block_case d hd hDCγ
    · have h1 : DC ≤ 2 * γ * (r' + 2) := by
        have := hcols
        push Not at this
        have h := this (by omega)
        omega
      have h2 : DR ≤ 2 * d * (r' + 2) := by
        have := hrows
        push Not at this
        have h := this (by omega)
        omega
      exact proj_case hd hγ hDR hDC h2 h1

/-- **Theorem 8, sharpness of the criterion.** For every `r, d, γ ≥ 1` and every pair of
positive integers `D_R, D_C` satisfying neither distance regime, there are dimensions
`s, v` and a rational `s × v` matrix `W` with two distinct decompositions
`W = L₁ + E₁ = L₂ + E₂`, both of rank exactly `r`, both low-rank parts having row-space
distance exactly `D_R` and column-space distance exactly `D_C`, and both error parts
having at most `d` nonzeros in each row and at most `γ` in each column. -/
theorem sharp_converse {r d γ DR DC : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ)
    (hDR : 1 ≤ DR) (hDC : 1 ≤ DC)
    (hcols : ¬ (2 * d < DR ∧ 2 * γ * (r + 1) < DC))
    (hrows : ¬ (2 * γ < DC ∧ 2 * d * (r + 1) < DR)) :
    ∃ (s v : ℕ) (W L₁ E₁ L₂ E₂ : Matrix (Fin s) (Fin v) ℚ),
      W = L₁ + E₁ ∧ W = L₂ + E₂ ∧ L₁ ≠ L₂ ∧
      L₁.rank = r ∧ L₂.rank = r ∧
      ExactDistance (span ℚ (Set.range L₁.row)) DR ∧
      ExactDistance (span ℚ (Set.range L₁.col)) DC ∧
      ExactDistance (span ℚ (Set.range L₂.row)) DR ∧
      ExactDistance (span ℚ (Set.range L₂.col)) DC ∧
      (∀ i, hammingNorm (E₁.row i) ≤ d) ∧ (∀ j, hammingNorm (E₁.col j) ≤ γ) ∧
      (∀ i, hammingNorm (E₂.row i) ≤ d) ∧ (∀ j, hammingNorm (E₂.col j) ≤ γ) := by
  obtain ⟨s, v, W, L₁, E₁, L₂, E₂, h⟩ := converseGoal_of hr hd hγ hDR hDC hcols hrows
  exact ⟨s, v, W, L₁, E₁, L₂, E₂, h.decomp₁, h.decomp₂, h.distinct, h.rank₁, h.rank₂,
    h.rowDist₁, h.colDist₁, h.rowDist₂, h.colDist₂,
    h.rowSparse₁, h.colSparse₁, h.rowSparse₂, h.colSparse₂⟩

end ThresholdCounting.RecoverConverse
