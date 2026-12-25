module
public import AuxiliaryPencilRun
@[expose] public section
namespace SliceCore.Block.Joint.TwoList.AuxPencil

/-- Axis lengths, indexed by prefix length and number of surviving forms.
An unused axis has length one, including those beyond the final prefix. -/
def size (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | 2, h, i => if i = 0 then h*k else if i = 1 then k else 1
  | 3, h, i => if i = 0 then h*2 else if i = 1 then k^2 else if i = 2 then k^2+1 else 1
  | m+4, h, i => if i = m+2 then k^increment (m+2) else
      if i = m+3 then k^increment (m+2)+1 else size k (m+2) (h*2) i

variable {k m h : ℕ}

theorem size_dummy (k m h i : ℕ) (hi : m ≤ i) : size k m h i = 1 := by
  induction m using Nat.strong_induction_on generalizing h with
  | ind m ih =>
    match m with
    | 0 | 1 => rfl
    | 2 => simp [size,show i ≠ 0 by omega,show i ≠ 1 by omega]
    | 3 => simp [size,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    | m+4 => simp [size,show i ≠ m+2 by omega,show i ≠ m+3 by omega,
        ih (m+2) (by omega) (h*2) (by omega)]

private theorem inc_le (i : ℕ) : increment i ≤ increment (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 | 3 => decide
    | i+4 =>
      rw [increment_double,show i+4+1=i+1+4 by omega,increment_double]
      exact Nat.mul_le_mul_left _ (ih (i+2) (by omega))

private theorem inc_big (hm : 2 ≤ m) : 3 ≤ increment m := by
  exact (show 3 ≤ increment 2 by decide).trans ((monotone_nat_of_le_succ inc_le) hm)

theorem rank_big (hk : 2 ≤ k) (hm : 2 ≤ m) : 2 ≤ k^(increment m - 2) := by
  have := inc_big hm
  have up := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ increment m - 2 by omega)
  rw [pow_one] at up
  exact hk.trans up

theorem rank_append (hk : ℕ) (m : ℕ) :
    hk^(increment (m+2) - 2) * hk^increment (m+2) = hk^(increment (m+4) - 2) ∧
    hk^increment (m+2) = hk^2 * hk^(increment (m+2) - 2) := by
  have := inc_big (show 2 ≤ m+2 by omega)
  rw [increment_double,← pow_add,← pow_add]
  exact ⟨congrArg (hk ^ ·) (by omega),congrArg (hk ^ ·) (by omega)⟩

theorem size_bounds (hk : 2 ≤ k) (hh : 0 < h) (hm : 2 ≤ m) (i : ℕ) :
    0 < size k m h i ∧ size k m h i ≤ h * 4^m * k^increment i := by
  have kp : 0 < k := by omega
  induction m using Nat.strong_induction_on generalizing h with
  | ind m ih =>
    have one : 0 < h * 4^m * k^increment i := by positivity
    have factor : 2 ≤ h * 4^m := by
      have w := Nat.pow_le_pow_right (show 0 < 4 by decide) hm
      have q := Nat.le_mul_of_pos_left (4^m) hh
      omega
    have double : 2 * k^increment i ≤ h * 4^m * k^increment i := Nat.mul_le_mul_right _ factor
    have pos : 0 < k^increment i := by positivity
    match m with
    | 0 | 1 => omega
    | 2 =>
      rw [size]
      split
      · subst i
        change 0 < h*k ∧ h*k ≤ h*4^2*k^2
        exact ⟨by positivity,Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by decide))
          (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ kp)⟩
      split
      · subst i
        change 0 < k ∧ k ≤ h*4^2*k^2
        exact ⟨kp,(show k ≤ k^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ kp).trans
          (Nat.le_mul_of_pos_left _ (by positivity))⟩
      exact ⟨Nat.one_pos,one⟩
    | 3 =>
      rw [size]
      split
      · subst i
        exact ⟨by positivity,(Nat.mul_le_mul_left h (show 2 ≤ 4^3 by decide)).trans
          (Nat.le_mul_of_pos_right _ pos)⟩
      split
      · subst i; exact ⟨pos, Nat.le_mul_of_pos_left _ (by positivity)⟩
      split
      · subst i
        have up := Nat.pow_le_pow_right kp (show 2 ≤ increment 2 by decide)
        exact ⟨by positivity,by omega⟩
      exact ⟨Nat.one_pos,one⟩
    | m+4 =>
      rw [size]
      split
      · subst i; exact ⟨pos,by omega⟩
      split
      · subst i
        have up : k^increment (m+2) ≤ k^increment (m+3) := Nat.pow_le_pow_right kp (inc_le (m+2))
        exact ⟨by positivity,by omega⟩
      obtain ⟨p,q⟩ := ih (m+2) (by omega) (show 0 < h*2 by positivity) (by omega)
      refine ⟨p,q.trans (Nat.mul_le_mul_right _ ?_)⟩
      calc
        _ = 2 * (h * 4^(m+2)) := by ring
        _ ≤ 16 * (h * 4^(m+2)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

theorem fee_step (hk : 2 ≤ k) (m h : ℕ) :
    h * 2 * 4^(m+2) * k^2 + h * (k^2 + (k^2+1)) ≤ h * 4^(m+4) * k^2 := by
  have w : k^2 + (k^2+1) ≤ 3 * (4^(m+2) * k^2) := by
    have : k^2 ≤ 4^(m+2) * k^2 := Nat.le_mul_of_pos_left _ (by positivity)
    have : 0 < k^2 := by positivity
    omega
  calc
    _ ≤ h * 2 * 4^(m+2) * k^2 + h * (3 * (4^(m+2) * k^2)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _
    _ = 5 * (h * 4^(m+2) * k^2) := by ring
    _ ≤ 16 * (h * 4^(m+2) * k^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

#check size_bounds
#print axioms size_bounds
#check rank_append
#print axioms rank_append
end SliceCore.Block.Joint.TwoList.AuxPencil
