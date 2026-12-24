module

public import JointHalf

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

private theorem slope_telescope {a b u v : ℕ → ℕ} {N k e : ℕ}
    (endA : a k = 0) (endB : k * v k ≤ N * b k)
    (cmp : ∀ i, u i ≤ v i + e)
    (optA : ∀ i j, N * a j + i * u i ≤ N * a i + i * u j)
    (optB : ∀ i j, N * b j + i * v i ≤ N * b i + i * v j) :
    N * a 0 ≤ N * b 0 + k * e + v 0 := by
  -- The left endpoint for A and right endpoint for B leave exactly v 0 - v i.
  have telescope (i : ℕ) : N * a 0 + N * b i + i * u i + v i ≤
      N * b 0 + N * a i + i * v i + i * e + v 0 := by
    induction i with
    | zero => simp [add_comm]
    | succ i ih =>
      have ha := optA (i+1) i
      have hb := optB i (i+1)
      have hc := cmp i
      simp only [Nat.succ_mul] at ha ⊢
      omega
  have last := telescope k
  rw [endA, mul_zero] at last
  omega

/-- Compare the initial values of two optimized profiles by telescoping their slopes. -/
theorem slope_sum (a b u v : ℕ → ℕ) (N m e : ℕ) (pos : 0 < N)
    (large : m * v 0 < N) (endA : a (N*m) = 0)
    (endB : (N*m) * v (N*m) ≤ N * b (N*m))
    (cmp : ∀ i, u i ≤ v i + e)
    (optA : ∀ i j, N * a j + i * u i ≤ N * a i + i * u j)
    (optB : ∀ i j, N * b j + i * v i ≤ N * b i + i * v j) :
    a 0 ≤ b 0 + m * e := by
  by_cases hm : m = 0
  · simp [hm] at endA
    simp [endA]
  have small : v 0 < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)) large
  have last := slope_telescope endA endB cmp optA optB
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left pos).mp
  rw [Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Stopping `p` steps early saves more than the endpoint error when `e` is positive. -/
theorem slope_strict (a b u v : ℕ → ℕ) (N m e : ℕ) (pos : 0 < N)
    (large : m * v 0 < N) (p : ℕ) (hp : v 0 < p) (plen : p ≤ N*m)
    (endA : a (N*m-p) = 0)
    (endB : (N*m-p) * v (N*m-p) ≤ N * b (N*m-p)) (ep : 0 < e)
    (cmp : ∀ i, u i ≤ v i + e)
    (optA : ∀ i j, N * a j + i * u i ≤ N * a i + i * u j)
    (optB : ∀ i j, N * b j + i * v i ≤ N * b i + i * v j) :
    a 0 < b 0 + m * e := by
  have _ := large -- Kept for the common interface; `hp` replaces the rounding bound.
  have last := slope_telescope endA endB cmp optA optB
  have saving : v 0 < p * e := lt_of_lt_of_le hp (Nat.le_mul_of_pos_right p ep)
  have split := congrArg (· * e) (Nat.sub_add_cancel plen)
  rw [Nat.add_mul] at split
  apply (Nat.mul_lt_mul_left pos).mp
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

#check slope_sum
#print axioms slope_sum
#check slope_strict
#print axioms slope_strict

end SliceCore.Block.JointKernel
end
