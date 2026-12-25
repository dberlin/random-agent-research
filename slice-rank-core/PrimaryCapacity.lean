module

public import PrimaryLayout

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

private theorem slope_mono (i : ℕ) : slope i ≤ slope (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      have h := ih j (by omega)
      change 2 + 2 * slope j ≤ 2 + 2 * slope (j+1)
      omega

theorem increment_ge {i : ℕ} (hi : 2 ≤ i) : 3 ≤ increment i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [increment]
  exact Nat.add_le_add_left ((monotone_nat_of_le_succ slope_mono) (show 1 ≤ j+1 by omega)) 2

/-- The prefix has room for the next axis with at least a factor k to spare. -/
theorem prefix_gap {i : ℕ} (hi : 2 ≤ i) : increment i + 1 ≤ twicePower i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    have growth : increment (j+3) ≤ 2 * increment (j+2) := by
      have h := slope_mono j
      change 2 + (2 + 2 * slope j) ≤ 2 * (2 + slope (j+1))
      omega
    change increment (j+3) + 1 ≤ twicePower (j+2) + increment (j+2)
    omega

variable {C k n s : ℕ}

theorem prefix_room (hc : C ≤ k) (hk : 0 < k) (hn : 2 ≤ n) :
    C * k ^ increment n ≤ points k n := by
  calc
    _ ≤ k ^ (increment n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hc
    _ ≤ k ^ twicePower n := Nat.pow_le_pow_right hk (prefix_gap hn)
    _ ≤ _ := points_lower _ _

theorem output_room (hc : C^2 + 1 ≤ k) (hn : 3 ≤ n) :
    (C*k^2)*(C*k^2)+1 ≤ points k n := by
  have hk : 0 < k := by omega
  have exp : 5 ≤ twicePower n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := prefix_gap (show 2 ≤ j+2 by omega)
    have l := increment_ge (show 2 ≤ j+2 by omega)
    rw [twicePower]; omega
  calc
    _ ≤ (C^2+1)*k^4 := by nlinarith only [show 1 ≤ k^4 from Nat.one_le_pow _ _ hk]
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ hc
    _ = k^5 := by ring
    _ ≤ k ^ twicePower n := Nat.pow_le_pow_right hk exp
    _ ≤ _ := points_lower _ _

/-- All non-output widths are scaled by the same constant. The output has
exactly one group per data tensor; no label is added for a marker. -/
def side (C k n s i : ℕ) := if i = n then s * points k n else C * k ^ increment i

theorem side_le (hk : 0 < k) (hc : C ≤ k) (hn : 3 ≤ n) (hs : 0 < s) (i : ℕ) :
    C * k ^ increment i ≤ side C k n s i := by
  unfold side
  split
  · subst i
    exact (prefix_room hc hk (by omega)).trans (Nat.le_mul_of_pos_left _ hs)
  · exact le_rfl

theorem guard_room {K i : ℕ} (hk : K < k) (hc : 0 < C) (hi : 2 ≤ i) :
    K*k^2 + 1 ≤ C*k^increment i := by
  have pos : 0 < k := by omega
  apply Nat.succ_le_of_lt
  calc
    _ < k*k^2 := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ = k^3 := by ring
    _ ≤ k^increment i := Nat.pow_le_pow_right pos (increment_ge hi)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hc

#check prefix_gap
#print axioms prefix_gap
#check prefix_room
#print axioms prefix_room
#check output_room
#print axioms output_room
#check side_le
#print axioms side_le
#check guard_room
#print axioms guard_room
end SliceCore.Block.Joint.TwoList
