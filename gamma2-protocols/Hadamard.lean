import Tree
import Walsh

/-!
# The inner-product sign matrix

The sign matrix of inner product mod 2 on `𝔽₂^d` is the character table `chi x y`.

* `hadamard_fact`: every factorization of `chi` with constant row bounds `α, β` has
  `2^d ≤ α β`, that is `γ₂(chi)² ≥ 2^d`.
* `ip_leaves`: a valid tree with unit root computing inner product mod 2 (in the sense of
  `VTree.SignLeaves`) has at least `2^d` leaves.
-/

namespace Gamma2Protocols

open Finset

variable {d : ℕ}

theorem hadamard_fact {α β : ℝ}
    (h : Fact (fun x y : Cube d => chi x y) (fun _ => α) (fun _ => β)) : (2:ℝ) ^ d ≤ α * β := by
  obtain ⟨ι, hι, U, V, hT, hU, hV⟩ := h
  set N : ℝ := (2:ℝ) ^ d with hN
  have Npos : 0 < N := by positivity
  let W : Cube d → ι → ℝ := fun y i => ∑ x, U x i * chi x y
  -- `N² = ∑ (y,i) W V`
  have h1 : N * N = ∑ q : Cube d × ι, W q.1 q.2 * V q.1 q.2 := by
    have hrow : ∀ x : Cube d, ∑ y : Cube d, chi x y * chi x y = N := by
      intro x; simp [chi_mul_self, card_cube, hN]
    calc N * N = ∑ x : Cube d, ∑ y : Cube d, chi x y * chi x y := by
          simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube, hN]
      _ = ∑ x : Cube d, ∑ y : Cube d, chi x y * ∑ i, U x i * V y i := by
          simp only [← hT]
      _ = ∑ q : Cube d × ι, W q.1 q.2 * V q.1 q.2 := by
          rw [Fintype.sum_prod_type]
          simp only [W, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by ring))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube d × ι))
    (fun q => W q.1 q.2) (fun q => V q.1 q.2)
  rw [← h1] at hcs
  have hW : ∑ q : Cube d × ι, W q.1 q.2 ^ 2 ≤ N * (N * α) := by
    have : ∑ q : Cube d × ι, W q.1 q.2 ^ 2 = N * ∑ x, ∑ i, U x i ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [W]
      have hp : ∀ i, ∑ y : Cube d, (∑ x, U x i * chi x y) ^ 2 = N * ∑ x, U x i ^ 2 :=
        fun i => parseval (fun x => U x i)
      simp_rw [hp, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ Npos.le
    calc ∑ x, ∑ i, U x i ^ 2 ≤ ∑ _x : Cube d, α := Finset.sum_le_sum (fun x _ => hU x)
      _ = N * α := by simp [card_cube, hN]
  have hV' : ∑ q : Cube d × ι, V q.1 q.2 ^ 2 ≤ N * β := by
    rw [Fintype.sum_prod_type]
    calc ∑ y, ∑ i, V y i ^ 2 ≤ ∑ _y : Cube d, β := Finset.sum_le_sum (fun y _ => hV y)
      _ = N * β := by simp [card_cube, hN]
  have hβ0 : 0 ≤ N * β := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hV'
  have key : (N * N) ^ 2 ≤ N * (N * α) * (N * β) :=
    hcs.trans (mul_le_mul hW hV' (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (by nlinarith [(Finset.sum_nonneg (fun q _ => sq_nonneg (W q.1 q.2)) :
        (0:ℝ) ≤ ∑ q : Cube d × ι, W q.1 q.2 ^ 2), hW]))
  have : N ^ 3 * N ≤ N ^ 3 * (α * β) := by nlinarith [key]
  exact le_of_mul_le_mul_left this (by positivity)

/-- **Inner product mod 2 needs `2^d` leaves.** -/
theorem ip_leaves {κ : Type} [Fintype κ] (t : VTree (Cube d) (Cube d) κ) (ht : t.Valid)
    (e : κ → ℝ) (he : nsq e = 1) (ha : ∀ x, t.a x = e) (hb : ∀ y, t.b y = e)
    (hS : t.SignLeaves (fun x y => chi x y)) : (2:ℝ) ^ d ≤ t.leaves := by
  have := hadamard_fact (VTree.sign_fact _ t ht e he ha hb hS)
  rwa [one_mul] at this

end Gamma2Protocols
