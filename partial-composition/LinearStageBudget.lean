module
public import LinearStageFill

@[expose] public section
namespace PartialComposition.Secret
open Finset

/-- The last term in the maximum sum already covers the budget at length `r`.
    Fill at the least positive feasible length, with the final stage first. -/
theorem stageBudget {a B r : ℕ} (hr : 0 < r)
    (growth : B * 4^(r-1) ≤ 4 * 5^(r-1)) (lo : r * (a + 4) ≤ B) :
    ∃ l : List ℕ, 0 < l.length ∧ l.length ≤ r ∧ l.head? = some 4 ∧
      (∀ t ∈ l, 4 ≤ t) ∧ l.IsChain (fun t u => 2*u+1 ≤ 3*t) ∧
      l.length*a + l.sum = B ∧
      ∀ h : ℕ, 0 < h → h < l.length → h*a + ∑ j ∈ range h, stageMax j < B := by
  have cap : B ≤ r*a + ∑ j ∈ range r, stageMax j := by
    obtain _ | n := r
    · omega
    rw [Nat.succ_sub_one, mul_comm B] at growth
    have bound : B ≤ stageMax n :=
      Nat.le_of_mul_le_mul_left (growth.trans (stageMax_growth n)) (Nat.pow_pos (by decide))
    rw [sum_range_succ]
    omega
  have feasible : ∃ h : ℕ, 0 < h ∧ B ≤ h*a + ∑ j ∈ range h, stageMax j :=
    ⟨r, hr, cap⟩
  obtain ⟨pos, hi⟩ := Nat.find_spec feasible
  have le := Nat.find_min' feasible (m := r) ⟨hr, cap⟩
  obtain ⟨l, len, head, lb, chain, total⟩ :=
    stageFill pos ((Nat.mul_le_mul_right _ le).trans lo) hi
  refine ⟨l, ?_, ?_, head, lb, chain, ?_, ?_⟩
  · exact len.symm ▸ pos
  · exact len.symm ▸ le
  · rw [len]; exact total
  · rw [len]
    intro h hp hl
    exact lt_of_not_ge fun ge => Nat.find_min feasible hl ⟨hp, ge⟩

/-- Each four backward steps at growth factor `5/4` at least double capacity. -/
theorem stageBudget_doubling (t : ℕ) : 2^t * 4^(4*t) ≤ 5^(4*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, pow_succ (2 : ℕ) t, pow_add (4 : ℕ) (4*t) 4,
      pow_add (5 : ℕ) (4*t) 4, mul_mul_mul_comm]
    exact Nat.mul_le_mul ih (by decide)

/-- Taking `t` to be the ceiling binary logarithm of `B` gives a logarithmic
    length bound whenever even `1 + 4*t` stages at their minima fit. -/
theorem stageBudget_log {a B t : ℕ} (ht : B ≤ 2^t) (lo : (1 + 4*t) * (a + 4) ≤ B) :
    ∃ l : List ℕ, 0 < l.length ∧ l.length ≤ 1 + 4*t ∧ l.head? = some 4 ∧
      (∀ u ∈ l, 4 ≤ u) ∧ l.IsChain (fun u v => 2*v+1 ≤ 3*u) ∧
      l.length*a + l.sum = B ∧
      ∀ h : ℕ, 0 < h → h < l.length → h*a + ∑ j ∈ range h, stageMax j < B := by
  apply stageBudget (by omega) _ lo
  rw [Nat.add_sub_cancel_left]
  have bound := (Nat.mul_le_mul_right _ ht).trans (stageBudget_doubling t)
  omega

#check stageBudget
#print axioms stageBudget
#check stageBudget_doubling
#print axioms stageBudget_doubling
#check stageBudget_log
#print axioms stageBudget_log
end PartialComposition.Secret
