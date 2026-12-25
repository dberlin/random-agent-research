module
public import SignalPrice
public import LinearPlan

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset LocalRead

private theorem step {k h p : ℕ} (hp : k ≤ 4*p) :
    (k - 16*(h+1)) * (p+4) ≤ (k - 16*h) * p := by
  by_cases small : k ≤ 16*(h+1)
  · rw [Nat.sub_eq_zero_of_le small, zero_mul]; exact Nat.zero_le _
  have gap : k - 16*h = k - 16*(h+1) + 16 := by omega
  rw [gap, Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add_left (by omega) _

private theorem ratio_list {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (l : List ℕ)
    (fit : Fits N l) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    (groups N - 16*l.length) * cost v 4 l ≤ groups N * cost v 0 l := by
  induction l with
  | nil => simp [cost]
  | cons t l ih =>
    obtain ⟨J, size, stop⟩ := optimum v l (label_room large fit.tail.1 chain.tail)
    have hp := quarter large v l (origin N l) J (stop _)
    rw [size] at hp
    rw [List.length_cons, cost, cost, Nat.add_zero, Nat.mul_left_comm]
    calc
      _ ≤ cost v 4 l * ((groups N - 16*l.length) * price v l) :=
        Nat.mul_le_mul_left _ (step hp)
      _ = (groups N - 16*l.length) * cost v 4 l * price v l := by ring
      _ ≤ groups N * cost v 0 l * price v l := Nat.mul_le_mul_right _ (ih fit.tail.1 chain.tail)
      _ = _ := Nat.mul_assoc _ _ _

theorem ratio {N : ℕ} (large : 16 ≤ depth N) :
    (groups N - 16*(plan N).length) * cost (valid large) 4 (plan N) ≤
      groups N * cost (valid large) 0 (plan N) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  exact ratio_list large (valid large) _ total.le chain

private theorem square_bound {n : ℕ} (hn : 16 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem close {N : ℕ} (large : 16 ≤ depth N) (q : ℕ) (big : q+1 ≤ depth N) :
    q * cost (valid large) 4 (plan N) ≤ (q+1) * cost (valid large) 0 (plan N) := by
  have nz : Nat.log 2 N ≠ 0 := by
    intro h
    simp [depth, h] at large
  have log_le : Nat.log 2 N ≤ labels N := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_log_le_self 2 (by have := base_size large; omega : N ≠ 0)).trans
      ((Nat.le_self_pow (by decide) N).trans (label_bound N))
  have sq := (square_bound large).trans ((Nat.pow_log_le_self 2 nz).trans log_le)
  have len := (plan_spec large).2.1
  have cap : (q+1) * (16*(plan N).length) ≤ groups N := by
    calc
      _ ≤ depth N * (128 * depth N) := Nat.mul_le_mul big (by omega)
      _ = 128 * (depth N * depth N) := by ring
      _ ≤ 128 * labels N := Nat.mul_le_mul_left _ sq
      _ ≤ _ := (group_bound large).1
  have coeff : groups N * q ≤ (q+1) * (groups N - 16*(plan N).length) := by
    rw [Nat.mul_sub, Nat.succ_mul, Nat.mul_comm (groups N) q]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < groups N by have := (group_bound large).2.1; omega)
  rw [← Nat.mul_assoc, Nat.mul_left_comm (groups N) (q+1)]
  refine (Nat.mul_le_mul_right _ coeff).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (ratio large)

#check ratio
#print axioms ratio
#check close
#print axioms close
end PartialComposition.Secret.Linear.Signal
