module

public import SlotWidth

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Slot
variable {N : ℕ}

/-- The charged live slots still occupy at most one half-row of the
    available space, after including one factor of k for comparison. -/
lemma live_space (large : 32 ≤ depth N) :
    2 * groups N * (rows N * alphabet 4 * groups N ^ (plan N).length) ≤ N := by
  have sixteen : 16 ≤ depth N := by omega
  have h := (plan_spec sixteen).2.1
  have cost := (scale_room large).2
  have a := Nat.mul_le_mul_right (8 * bits N + 50) h
  have b := Nat.mul_le_mul_left (plan N).length (show bits N ≤ 8 * bits N + 50 by omega)
  have c := Nat.le_mul_of_pos_left (8 * bits N + 50) (show 0 < 1 + 4*(depth N+1) by omega)
  have room : 1 + bits N + (3 * budget N / 4 + 2*(4+12) + bits N * (plan N).length) ≤ budget N := by
    rw [Nat.mul_comm (bits N)]
    omega
  change 2^1 * 2^bits N * (2^(3 * budget N / 4) * 2^(2*(4+12)) *
    (2^bits N)^(plan N).length) ≤ N
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  exact power_bound sixteen room

/-- All three deletion statements have a reserve of at most N/k, with
    the exact smaller routed and paired reserves retained. -/
theorem space (large : 32 ≤ depth N) :
    reserve N ≤ exactReserve N ∧ exactReserve N ≤ slotReserve N ∧ groups N * slotReserve N ≤ N := by
  have b := (scale_room large).2
  have c := Nat.le_mul_of_pos_left (8 * bits N + 50) (show 0 < 1 + 4*(depth N+1) by omega)
  have r : 2 ≤ rows N := by
    change 2^1 ≤ 2^(3 * budget N / 4)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ r)) _,?_⟩
  have x := Nat.mul_div_le N (2*groups N)
  have y := live_space large
  have h := Nat.add_le_add x y
  rw [← Nat.mul_add,Nat.mul_assoc] at h
  change 2 * (groups N * slotReserve N) ≤ N + N at h
  omega

end PartialComposition.Secret.Linear.Erasure
