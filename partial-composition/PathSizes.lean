module
public import PathTests

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

private theorem history_size {N : ℕ} (large : 16 ≤ depth N) :
    2^(plan N).length ≤ N := by
  obtain ⟨_, _, _, lower, _, total, _⟩ := plan_spec large
  have len (l : List ℕ) (lb : ∀ t ∈ l, 4 ≤ t) : l.length ≤ l.sum := by
    induction l with
    | nil => exact le_rfl
    | cons t l ih =>
      obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp lb
      have := ih hl
      rw [List.length_cons, List.sum_cons]
      omega
  exact power_bound large ((len _ lower).trans ((Nat.le_add_left _ _).trans total.le))

private theorem circuit_bound {N h k m : ℕ} (hist : 2^h ≤ N) (pos : N ≠ 0) (sum : m = 2+k) :
    2^h * (h+1) * 2^(k * Nat.log 2 N) ≤ N^m := by
  have tests : h+1 ≤ 2^h := Nat.lt_two_pow_self
  rw [sum, Nat.mul_comm k, pow_mul, pow_add, pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul hist (tests.trans hist))
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos) k)

theorem circuit_charge {N : ℕ} (large : 16 ≤ depth N) :
    let h := (plan N).length
    2^h * (h+1) * 2^(2064 * Nat.log 2 N) ≤ N^2066 := by
  have hist := history_size large
  exact circuit_bound hist (Nat.ne_of_gt ((Nat.pow_pos (by decide)).trans_le hist)) rfl

theorem seed_charge {N : ℕ} (large : 16 ≤ depth N) :
    groups N - labels N + 1 ≤ 2064 * Nat.log 2 N := by
  obtain ⟨nonempty, _, _, _, _, total, _⟩ := plan_spec large
  have fit : Fits N (plan N) := total.le
  cases e : plan N with
  | nil => simp [e] at nonempty
  | cons t l =>
    rw [e] at fit
    have := edge_charge large fit
    omega

#check circuit_charge
#print axioms circuit_charge
#check seed_charge
#print axioms seed_charge
end PartialComposition.Secret.Linear.LocalRead
