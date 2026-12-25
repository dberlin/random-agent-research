module
public import SweepColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep

variable {N : ℕ}

/-- Round the candidate count only once, after taking the eighth power. -/
theorem bit_scale (large : 16 ≤ depth N) :
    2^labels N ≤ 2*N^8 ∧ groups N ≤ 2048*(Nat.log 2 N+1) ∧
    groups N ^ (plan N).length ≤ N := by
  refine ⟨?_, ?_, ?_⟩
  · have pos : 0 < N := (by decide : 0 < 2^51).trans_le (base_size large)
    have h : labels N ≤ Nat.log 2 (N^8) + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity))
  · have nz : Nat.log 2 N ≠ 0 := by intro h; simp [depth, h] at large
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_bound N)).trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left 2048 ((Nat.pow_log_le_self 2 nz).trans (Nat.le_succ _))
  · rw [groups, ← pow_mul, mul_comm (bits N)]
    apply power_bound large
    exact (Nat.le_add_right _ _).trans_eq (plan_spec large).2.2.2.2.2.1

/-- The two sweep passes and the path writes fit one explicit bit budget. -/
theorem bit_budget (large : 16 ≤ depth N) :
    128 * groups N ^ 2 * 2^labels N + 4 * groups N ^ (plan N).length * groups N ≤
      2^31 * N^8 * (Nat.log 2 N+1)^2 := by
  obtain ⟨labels_le, groups_le, paths_le⟩ := bit_scale large
  have paths := paths_le.trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)
  have width := groups_le.trans (Nat.mul_le_mul_left 2048
    (Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.log 2 N + 1)))
  refine (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left groups_le 2)) labels_le)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 paths) width)).trans ?_
  calc
    _ = (128 * 2048^2 * 2 + 4 * 2048) * N^8 * (Nat.log 2 N+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

#check bit_scale
#print axioms bit_scale
#check bit_budget
#print axioms bit_budget
end PartialComposition.Secret.Linear.Sweep
