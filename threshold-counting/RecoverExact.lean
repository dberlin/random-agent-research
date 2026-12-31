module

public import RecoverConverseProj
public import RecoverConverseDim

@[expose] public section

/-!
# Theorem 8: attaining the minimum dimensions at simultaneous equality

At the upper distances every block of the projector example survives in full.
Counting its fibres before reindexing gives the dimensions in `dim_bounds`.
-/

namespace ThresholdCounting.RecoverConverse

private theorem endpoint_card (n b : ℕ) :
    Fintype.card (FibIx (pk n b (2 * b * (n + 2)))) = 4 * b * (n + 1) := by
  have full : ∀ i, pk n b (2 * b * (n + 2)) i = 2 * b := by
    intro i
    unfold pk
    split
    · next hi =>
        apply min_eq_left
        have h : 2 * b * (i.val + 1) ≤ 2 * b * (n + 2) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)
        rw [Nat.mul_add, Nat.mul_one] at h
        omega
    · rfl
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, full, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

variable {r d γ : ℕ}

/-- Both decompositions attain the upper distances on the same `4γr × 4dr` matrix. -/
theorem endpoint_attained (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    ∃ W L₁ E₁ L₂ E₂ : Matrix (Fin (4 * γ * r)) (Fin (4 * d * r)) ℚ,
      Spec r d γ (2 * d * (r + 1)) (2 * γ * (r + 1)) W L₁ E₁ L₂ E₂ := by
  cases r with
  | zero => omega
  | succ n =>
    have h := proj_spec (r := n) (DR := 2 * d * (n + 2)) (DC := 2 * γ * (n + 2))
      hd hγ (Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.mul_pos (by decide) hγ) (Nat.succ_pos _)) le_rfl le_rfl
    exact ⟨_, _, _, _, _, h.reindex (Fintype.equivFinOfCardEq (endpoint_card n γ)).symm
      (Fintype.equivFinOfCardEq (endpoint_card n d)).symm⟩

/-- The minimum is simultaneous, in the coordinatewise order on dimension pairs. -/
theorem endpoint_dimensions (hr : 1 ≤ r) (hd : 1 ≤ d) (hγ : 1 ≤ γ) :
    IsLeast {p : ℕ × ℕ | ∃ W L₁ E₁ L₂ E₂ : Matrix (Fin p.1) (Fin p.2) ℚ,
      Spec r d γ (2 * d * (r + 1)) (2 * γ * (r + 1)) W L₁ E₁ L₂ E₂}
      (4 * γ * r, 4 * d * r) := by
  refine ⟨endpoint_attained hr hd hγ, ?_⟩
  rintro ⟨s, v⟩ ⟨W, L₁, E₁, L₂, E₂, h⟩
  have ha : Amb r d γ L₁ L₂ E₁ E₂ :=
    ⟨h.decomp₁.symm.trans h.decomp₂, h.rank₁, h.rank₂.le, h.distinct,
      h.rowSparse₁, h.colSparse₁, h.rowSparse₂, h.colSparse₂, h.colDist₁.1, h.rowDist₁.1⟩
  change 4 * γ * r ≤ s ∧ 4 * d * r ≤ v
  simpa only [Fintype.card_fin] using dim_bounds ha hr hd hγ

#print axioms proj_spec
#print axioms endpoint_attained
#print axioms endpoint_dimensions

end ThresholdCounting.RecoverConverse
