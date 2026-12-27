module

public import RecoverClean
public import RecoverHeight

/-! The height of the recovered matrix does not inherit a factorial search cost.
Each output entry has its own clean minor certificate in the *original* input.
Neither the certifying rows nor the certifying columns are algorithm inputs. -/
@[expose] public section
namespace ThresholdCounting.Recover
open Finset Matrix Submodule ImplicitRecovery

variable {s v r d γ N : ℕ} {W L E : Matrix (Fin s) (Fin v) ℚ}

private theorem height_of_columns (hw : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1)))
    (hn : ∑ a, ∑ b, heightBits (W a b) ≤ N) (i : Fin s) (j : Fin v) :
    heightBits (L i j) ≤ 2 * ((Nat.log 2 (r + 1) + 1 + (N + N)) * (r + 1) + 1) := by
  obtain ⟨I, J, x, hd, hx, he⟩ := clean_minor hw hr her hec
    (fun z hz hnz => lt_of_le_of_lt (by omega : d ≤ 2 * d) (hrow z hz hnz))
    (fun z hz hnz => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : γ ≤ 2 * γ))
      (hcol z hz hnz)) i j
  rw [he]
  exact (minor_heights W I J i j x hd hx hn).2

/-- Under either recovery promise every entry of the low-rank part has linear
height in `r+1` times the input length plus the logarithm of the rank. This
includes the empty minor and both zero budgets. -/
theorem recovered_height (hw : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1))))
    (hn : ∑ a, ∑ b, heightBits (W a b) ≤ N) (i : Fin s) (j : Fin v) :
    heightBits (L i j) ≤ 2 * ((Nat.log 2 (r + 1) + 1 + (N + N)) * (r + 1) + 1) := by
  rcases hd with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
  · exact height_of_columns hw hr her hec hrow hcol hn i j
  · have ht := congrArg Matrix.transpose hw
    rw [transpose_add] at ht
    exact height_of_columns ht (L.rank_transpose.trans hr) hec her hcol hrow
      (by simp only [transpose_apply]; rw [Finset.sum_comm]; exact hn) j i

#print axioms recovered_height
end ThresholdCounting.Recover
