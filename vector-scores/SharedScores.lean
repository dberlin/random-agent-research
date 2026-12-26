module

public import AnfRank
public import SharedTerms
public import JointScores

@[expose] public section

namespace VectorScores.Circuit

variable {X Y J I D B : Type*} [Fintype I] [Fintype D] [Fintype B]

/-- Reusing the same ternary gates in all binary scores lets us charge only
linearly independent subsets of their coefficient vectors. -/
theorem shared_equality_rank [Fintype Y] (N : Circuit X Y J I D)
    (P : B → Circuit X Y J I D) (hraw : ∀ b, (P b).raw = N.raw)
    (htest : ∀ b, (P b).test = N.test) (j l : J) :
    (Matrix.of fun x y => if N.jointColor P j x y = N.jointColor P l x y
      then (1 : ZMod 2) else 0).rank ≤ 3 ^ Fintype.card D * independentCost (binaryWeights P) := by
  obtain ⟨c, A, hA, he⟩ := N.sharedTerms P hraw htest j l
  let T := Matrix.of fun x y => if N.score j x y = N.score l x y then (1 : ZMod 2) else 0
  let V := Matrix.of fun x y =>
    if ∑ i, (A i x y) • binaryWeights P i = c then (1 : ZMod 2) else 0
  have e : (Matrix.of fun x y => if N.jointColor P j x y = N.jointColor P l x y
      then (1 : ZMod 2) else 0) = T.hadamard V := by
    ext x y
    simp only [jointColor, Matrix.of_apply, Prod.mk.injEq, Matrix.hadamard_apply, T, V, he]
    by_cases h : N.score j x y = N.score l x y <;> simp [h]
  rw [e]
  exact (hadamard_rank_le T V).trans
    (Nat.mul_le_mul (N.score_equality_rank j l) (anf_rank_le (binaryWeights P) c A hA))

/-- Both branches of Theorem 7 on separated words of length `16*r`.
The gate indices include every middle gate, even those of zero binary weight. -/
theorem shared_sixteenth_bound {ℓ r : ℕ} (hℓ : 0 < ℓ) (hscale : ℓ = 16 * r)
    (N : Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (P : B → Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (hraw : ∀ b, (P b).raw = N.raw) (htest : ∀ b, (P b).test = N.test)
    (table : (B → ZMod 2) × (D → ZMod 3) → ZMod 2) (offset : ZMod 2)
    (hex : ∀ z x y, table (N.jointColor P z x y) = offset + ballMode r z x y) :
    (32 / 17 : ℝ) ^ r ≤
      (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
        (min (independentCost (binaryWeights P)) (∏ i, (2 * (P i).odd.card + 1)) : ℕ) := by
  let cost := min (independentCost (binaryWeights P)) (∏ i, (2 * (P i).odd.card + 1))
  have bound (j l : BitWord ℓ) :
      (Matrix.of fun x y => if N.jointColor P j x y = N.jointColor P l x y
        then (1 : ZMod 2) else 0).rank ≤ 3 ^ Fintype.card D * cost := by
    unfold cost
    rcases le_total (independentCost (binaryWeights P)) (∏ i, (2 * (P i).odd.card + 1)) with h | h
    · rw [min_eq_left h]
      exact N.shared_equality_rank P hraw htest j l
    · rw [min_eq_right h]
      exact N.joint_equality_rank P j l
  have h := N.joint_ball_cost hℓ (by omega : r ≤ ℓ) P table offset hex cost bound
  have ratio : (r : ℝ) / ℓ = 1 / 16 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), hscale, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [ratio, show (2 : ℝ) / (1 + 1 / 16) = 32 / 17 by norm_num] at h
  exact h

end VectorScores.Circuit
