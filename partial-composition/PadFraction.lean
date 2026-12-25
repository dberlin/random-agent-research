module
public import PadTree
import all LinearPlan
import all LinearSchedule

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset LocalRead
variable {N : ℕ}

private theorem capacity (large : 16 ≤ depth N) :
    (plan N).sum ≤ ∑ i ∈ range (plan N).length, stageMax i := by
  obtain ⟨_,_,head,lb,chain,_⟩ := plan_spec large
  cases h : plan N with
  | nil => simp
  | cons t l =>
    rw [h] at head lb chain
    simp only [List.head?_cons, Option.some.injEq] at head
    subst t
    have b := (tail_bounds 0 (by rfl : 4 ≤ stageMax 0) (List.forall_mem_cons.mp lb).2 chain).2
    simpa only [Nat.zero_add, Nat.add_comm 1 l.length, sum_range_succ stageMax 0,
      sum_range_zero, zero_add, stageMax, List.length_cons, List.sum_cons] using b

/-- A fixed number of levels cannot spend the logarithmic budget. -/
theorem height (large : 16 ≤ depth N) (r : ℕ)
    (big : r + ∑ i ∈ range r, stageMax i ≤ depth N) : r < (plan N).length := by
  by_contra! short
  have bound := (capacity large).trans (sum_le_sum_of_subset (range_mono short))
  have total := (plan_spec large).2.2.2.2.2.1
  have charge := Nat.mul_le_mul (short.trans ((Nat.le_add_right _ _).trans big)) (bits_bound N)
  have nz : Nat.log 2 N ≠ 0 := by intro h; simp [depth,h] at large
  have lo : (1+4*(depth N+1))*(depth N+15)+67 ≤ Nat.log 2 N :=
    (fit large).trans (Nat.pow_log_le_self 2 nz)
  unfold budget at total
  have spent : (plan N).length * bits N + (plan N).sum + 67 = Nat.log 2 N := by omega
  nlinarith

private theorem gain (q h : ℕ) (enough : 2*q ≤ h) : (q+1)*7^h ≤ 11^h := by
  have a : (q+1)*7^(2*q) ≤ 11^(2*q) := by
    clear enough
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, pow_add]
      nlinarith [Nat.zero_le (q * 7^(2*q)), Nat.zero_le (7^(2*q))]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left (by decide) _)

/-- For any desired denominator the depth cutoff depends only on it. -/
theorem vanishing (large : 16 ≤ depth N) (q : ℕ)
    (big : 2*q + ∑ i ∈ range (2*q), stageMax i ≤ depth N) :
    ∃ d, Recovers large d ∧ (q+1)*d ≤ groups N ^ (plan N).length := by
  refine ⟨_, upper large, ?_⟩
  have g := gain q _ (height large (2*q) big).le
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 11^(plan N).length)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (fraction large)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ g)

#check height
#print axioms height
#check vanishing
#print axioms vanishing
end PartialComposition.Secret.Linear.RecoveryBound
