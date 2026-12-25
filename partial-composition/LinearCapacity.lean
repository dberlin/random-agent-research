module
public import LinearSchedule

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N : ℕ} {t : ℕ} {l : List ℕ}

def groups (N : ℕ) := 2^bits N

def inputs (N : ℕ) : List ℕ → ℕ
  | [] => 2
  | t :: l => weight (bits N) l * (groups N * alphabet t)

def Fits (N : ℕ) (l : List ℕ) := l.length * bits N + l.sum ≤ budget N

theorem Fits.tail (h : Fits N (t :: l)) : Fits N l ∧ t ≤ budget N := by
  simp only [Fits, List.length_cons, List.sum_cons, Nat.succ_mul] at *
  omega

theorem base_size (large : 16 ≤ depth N) : 2^51 ≤ N := by
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (scale large).1

theorem label_bound (N : ℕ) : N^8 ≤ 2^labels N :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

theorem group_bound (large : 16 ≤ depth N) :
    128 * labels N ≤ groups N ∧ 128 ≤ groups N ∧ 8 ∣ groups N := by
  have n : 2 ≤ N := (by decide : 2 ≤ 2^51).trans (base_size large)
  have m : 0 < labels N := Nat.clog_pos (by decide)
    (lt_of_lt_of_le (by decide : 1 < 2^8) (Nat.pow_le_pow_left n 8))
  have k : 128 * labels N ≤ groups N := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have a : 3 ≤ bits N := by
    by_contra! neg
    have p : groups N ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega : bits N ≤ 2)
    omega
  exact ⟨k, by omega, pow_dvd_pow 2 a⟩

theorem power_bound (large : 16 ≤ depth N) {b : ℕ} (h : b ≤ budget N) : 2^b ≤ N :=
  (Nat.pow_le_pow_right (by decide) h).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^67)).trans (scale large).2.1)

theorem alphabet_bound (large : 16 ≤ depth N) (h : t ≤ budget N) :
    alphabet t ≤ 2^24 * N^2 := by
  rw [alphabet, show 2*(t+12) = 24+t*2 by omega, pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (power_bound large h) _)

theorem slots_bound (large : 16 ≤ depth N) (h : Fits N l) : weight (bits N) l ≤ N^6 := by
  have n := base_size large
  cases l with
  | nil => exact (show 1 ≤ N by omega).trans (Nat.le_self_pow (by decide) N)
  | cons t l =>
    have d : degree (bits N) (t :: l) ≤ N := power_bound large h
    calc
      _ ≤ 8 * (2^24 * N^2) * N := Nat.mul_le_mul (Nat.mul_le_mul_left _
        (alphabet_bound large h.tail.2)) d
      _ = 2^27 * N^3 := by ring
      _ ≤ N^3 * N^3 := Nat.mul_le_mul_right _ ((show 2^27 ≤ N by omega).trans
        (Nat.le_self_pow (by decide) N))
      _ = _ := by ring

/-- The extra factor `k` is unnecessary: use the consecutive-stage estimate
    before bounding the alphabet, including at the first expansion. -/
theorem input_bound (large : 16 ≤ depth N) (h : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) : inputs N l ≤ N^6 := by
  have n := base_size large
  cases l with
  | nil => exact (show 2 ≤ N by omega).trans (Nat.le_self_pow (by decide) N)
  | cons t l =>
    have d : degree (bits N) (t :: l) ≤ N := power_bound large h
    have q := alphabet_bound large h.tail.2
    calc
      _ = alphabet t * (2^bits N * weight (bits N) l) := by rw [inputs, groups]; ring
      _ ≤ alphabet t * (4 * alphabet t * degree (bits N) (t :: l)) :=
        Nat.mul_le_mul_left _ (weight_step chain)
      _ ≤ 2^24 * N^2 * (4 * (2^24 * N^2) * N) :=
        Nat.mul_le_mul q (Nat.mul_le_mul (Nat.mul_le_mul_left _ q) d)
      _ = 2^50 * N^5 := by ring
      _ ≤ N * N^5 := Nat.mul_le_mul_right _ (by omega)
      _ = N^6 := by ring

theorem label_room (large : 16 ≤ depth N) (h : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) : inputs N l < 2^labels N := by
  have n := base_size large
  exact lt_of_le_of_lt (input_bound large h chain)
    ((Nat.pow_lt_pow_right (by omega : 1 < N) (by decide : 6 < 8)).trans_le (label_bound _))

#check slots_bound
#print axioms slots_bound
#check input_bound
#print axioms input_bound
#check label_room
#print axioms label_room
end PartialComposition.Secret.Linear
