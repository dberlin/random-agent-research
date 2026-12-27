module

public import Move

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge Move Filter Topology
open scoped BigOperators

variable {I F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  {W : Cube I → F} {M K : ℝ} {a : Cube I → ℝ}

def tail (W : Cube I → F) (a : Cube I → ℝ) (β : ℝ) :=
  𝔼 x, ‖W x‖^2 * (if β ≤ a x then (1 : ℝ) else 0)

/-- Integrate thresholds `M r⁴` by halving `r`. The contribution halves at
successive scales, even when the auxiliary sampling rate has exceeded one. -/
theorem integrate (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ∀ x, a x ≤ M)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1 → M*r^4 * tail W a (M*r^4) ≤ K*r) :
    (𝔼 x, ‖W x‖^2 * a x) ≤ 16*K := by
  let b (r : ℝ) := 𝔼 x, ‖W x‖^2 * min (a x) (M*r^4)
  have step (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : b r ≤ b (r/2) + 8*K*r := by
    have h := ht (r/2) (by positivity) (by linarith)
    have he : M*r^4 * tail W a (M*(r/2)^4) ≤ 8*K*r := by linarith only [h]
    refine le_trans ?_ (add_le_add le_rfl he)
    unfold b
    rw [tail, mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    rw [mul_left_comm (M*r^4), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    split
    · rename_i h
      rw [min_eq_right h, mul_one]
      exact (min_le_right ..).trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [min_eq_left (not_le.mp h).le, mul_zero, add_zero]
      exact min_le_left ..
  have aux (n : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      b r ≤ 16*K*r + (M*r^4*size W)*(1/2)^n := by
    induction n generalizing r with
    | zero =>
      rw [pow_zero,mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [size,mul_expect]
      exact expect_le_expect fun x _ => by
        rw [mul_comm (M*r^4)]; exact mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)
    | succ n ih =>
      have hs := size_nonneg W
      rw [pow_succ (1/2 : ℝ)]
      linarith only [step r hr hr', ih (r/2) (by positivity) (by linarith),
        show 0 ≤ M*r^4*size W*(1/2)^n by positivity]
  have lim : Tendsto (fun n : ℕ => 16*K + (M*size W)*(1/2)^n) atTop (𝓝 (16*K)) := by
    simpa using (tendsto_const_nhds (x := 16*K)).add
      ((tendsto_const_nhds (x := M*size W)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)))
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n => by simpa [b, min_eq_left (ha _)] using aux n 1 zero_lt_one le_rfl

end AllJump
#check AllJump.integrate
#print axioms AllJump.integrate
