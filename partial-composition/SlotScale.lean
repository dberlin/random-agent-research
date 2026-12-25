module
public import LinearPlan
public import LinearCapacity

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset

private theorem room_pow {d : ℕ} (large : 32 ≤ d) :
    128 * ((1 + 4*(d+1)) * (8 * (d+11) + 50)) + 67 ≤ 2^d := by
  induction d, large using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; nlinarith

theorem scale_room {N : ℕ} (large : 32 ≤ depth N) :
    groups N ≤ 2080 * budget N ∧
    128 * ((1 + 4*(depth N+1)) * (8 * bits N + 50)) ≤ budget N := by
  have nz : Nat.log 2 N ≠ 0 := by
    intro h
    simp [depth, h] at large
  have cap : 2^depth N ≤ Nat.log 2 N := Nat.pow_log_le_self 2 nz
  unfold budget
  constructor
  · have labels_le : labels N ≤ (Nat.log 2 N + 1) * 8 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
    have groups_le : groups N ≤ 2048 * (Nat.log 2 N + 1) := by
      unfold groups
      cases hb : bits N with
      | zero => rw [pow_zero]; omega
      | succ b =>
        have prev : 2^b < 128 * labels N := by
          by_contra! h
          have : bits N ≤ b := Nat.clog_le_of_le_pow h
          omega
        rw [pow_succ]; omega
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) large).trans cap
    omega
  · have cost := Nat.mul_le_mul_left (1 + 4*(depth N+1))
      (show 8 * bits N + 50 ≤ 8 * (depth N+11) + 50 by have := bits_bound N; omega)
    have := (room_pow large).trans cap
    omega

theorem tax_sum {k : ℕ} {l : List ℕ} {t : ℕ} (ord : l.Pairwise (· < ·))
    (low : ∀ j ∈ l, t ≤ j) :
    (l.map (fun j => k / (384 * 2^j))).sum ≤ k / (192 * 2^t) := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    obtain ⟨later, rest⟩ := List.pairwise_cons.mp ord
    have tj := low j List.mem_cons_self
    have tail := ih (t := t+1) rest (fun i hi => Nat.lt_of_le_of_lt tj (later i hi))
    have head : k / (384 * 2^j) ≤ k / (384 * 2^t) :=
      Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) tj))
        (by positivity)
    rw [List.map_cons, List.sum_cons]
    refine (Nat.add_le_add head tail).trans ?_
    rw [pow_succ, ← Nat.mul_assoc, show 384 * 2^t = 192 * 2^t * 2 by ring,
      ← Nat.div_div_eq_div_mul]
    omega

#check scale_room
#print axioms scale_room
#check tax_sum
#print axioms tax_sum
end PartialComposition.Secret.Linear.Slot
