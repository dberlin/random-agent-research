module

public import RecoverConverseMain
public import RecoverConverseDim

@[expose] public section

/-!
# Axiom check for the sharpness converse of Theorem 8

Also a cheap check that the hypotheses of `sharp_converse` are satisfiable: the smallest
parameters `r = d = γ = D_R = D_C = 1` lie outside both regimes.
-/

namespace ThresholdCounting.RecoverConverse

/-- The hypotheses of the converse are satisfiable. -/
example : ∃ (s v : ℕ) (W L₁ E₁ L₂ E₂ : Matrix (Fin s) (Fin v) ℚ),
    W = L₁ + E₁ ∧ W = L₂ + E₂ ∧ L₁ ≠ L₂ ∧
    L₁.rank = 1 ∧ L₂.rank = 1 ∧
    ExactDistance (Submodule.span ℚ (Set.range L₁.row)) 1 ∧
    ExactDistance (Submodule.span ℚ (Set.range L₁.col)) 1 ∧
    ExactDistance (Submodule.span ℚ (Set.range L₂.row)) 1 ∧
    ExactDistance (Submodule.span ℚ (Set.range L₂.col)) 1 ∧
    (∀ i, hammingNorm (E₁.row i) ≤ 1) ∧ (∀ j, hammingNorm (E₁.col j) ≤ 1) ∧
    (∀ i, hammingNorm (E₂.row i) ≤ 1) ∧ (∀ j, hammingNorm (E₂.col j) ≤ 1) :=
  sharp_converse (r := 1) (d := 1) (γ := 1) (DR := 1) (DC := 1) le_rfl le_rfl le_rfl le_rfl le_rfl
    (by omega) (by omega)

#print axioms sharp_converse
#print axioms dim_bounds

end ThresholdCounting.RecoverConverse
