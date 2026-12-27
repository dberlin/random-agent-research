module

public import RecoverOutput
public import BinarySize
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ThresholdCounting.Recover
open Matrix Finset Submodule ImplicitRecovery

/-- The entire pair of recovered matrices, not the entries seen along one
successful branch, has polynomial encoding length in the observed input. -/
theorem recovered_length {s v r d γ N : ℕ} {W L E : Matrix (Fin s) (Fin v) ℚ}
    (hw : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1))))
    (hN : 2 ≤ N) (hs : s ≤ N) (hv : v ≤ N)
    (hn : ∑ a, ∑ b, scalarBits (W a b) ≤ N) :
    (∑ i, ∑ j, scalarBits (L i j)) + (∑ i, ∑ j, scalarBits (E i j)) ≤ N ^ 10 := by
  have hrN : r ≤ N := (hr ▸ rank_le_height L : r ≤ s).trans hs
  have hlog : Nat.log 2 (r + 1) ≤ N + 1 := (Nat.log_le_self _ _).trans (by omega)
  have h64 : 64 ≤ N ^ 6 := (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hN _)
  have hEach (i : Fin s) (j : Fin v) : scalarBits (L i j) + scalarBits (E i j) ≤ N ^ 8 := by
    have hW : scalarBits (W i j) ≤ N := le_trans (Finset.single_le_sum
      (f := fun k => scalarBits (W i k)) (fun _ _ => Nat.zero_le _) (mem_univ j))
      ((Finset.single_le_sum (f := fun a => ∑ k, scalarBits (W a k))
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hn)
    have hL : scalarBits (L i j) ≤ 2 * ((N + 1 + 1 + (N + N)) * (N + 1) + 1) :=
      (recovered_height hw hr her hec hd (N := N) hn i j).trans
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul
          (by omega) (by omega)) 1))
    have hE := ((Fits.of_bits (W i j)).add (Fits.of_bits (L i j)).neg).bits
    rw [show W i j + -L i j = E i j by
      rw [hw, Matrix.add_apply, add_comm (L i j), add_assoc, add_neg_cancel, add_zero]] at hE
    refine le_trans (b := 64 * N ^ 2) ?_ ?_
    · nlinarith [Nat.mul_le_mul_right N hN]
    · rw [show 8 = 6 + 2 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ h64
  rw [← Finset.sum_add_distrib]
  refine le_trans (b := ∑ _i : Fin s, ∑ _j : Fin v, N ^ 8) (sum_le_sum fun i _ => ?_) ?_
  · rw [← Finset.sum_add_distrib]
    exact sum_le_sum fun j _ => hEach i j
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul hs (Nat.mul_le_mul_right _ hv)).trans_eq
      (by rw [← pow_succ', ← pow_succ'])

#print axioms recovered_length
end ThresholdCounting.Recover
