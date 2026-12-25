module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.List.Chain

@[expose] public section
namespace PartialComposition.Secret
open Finset

/-- Largest allowed exponent `j` steps back from the final stage. -/
def stageMax : ℕ → ℕ
  | 0 => 4
  | j+1 => (3 * stageMax j - 1) / 2

theorem four_le_stageMax (j : ℕ) : 4 ≤ stageMax j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [stageMax]; omega

theorem stageMax_growth (j : ℕ) : 4 * 5^j ≤ 4^j * stageMax j := by
  induction j with
  | zero => simp [stageMax]
  | succ j ih =>
    have step : 5 * stageMax j ≤ 4 * stageMax (j+1) := by
      have := four_le_stageMax j
      rw [stageMax]; omega
    calc
      4 * 5^(j+1) = 4 * 5^j * 5 := by rw [pow_succ, mul_assoc]
      _ ≤ 4^j * stageMax j * 5 := Nat.mul_le_mul_right _ ih
      _ = 4^j * (5 * stageMax j) := by rw [mul_assoc, mul_comm (stageMax j)]
      _ ≤ 4^j * (4 * stageMax (j+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [pow_succ, mul_assoc]

private theorem chain_fours (n t : ℕ) (ht : 4 ≤ t) :
    (t :: List.replicate n 4).IsChain (fun t u => 2*u+1 ≤ 3*t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.isChain_cons_cons]
    exact ⟨by omega, ih 4 le_rfl⟩

/-- With the prefix through index `j` saturated, put as much as possible into
    the next stage, reserving four for each remaining stage. -/
private theorem fill_tail (j n s : ℕ) (lo : n*4 ≤ s)
    (hi : (∑ i ∈ range (j+1), stageMax i) + s ≤ ∑ i ∈ range (j+1+n), stageMax i) :
    ∃ l : List ℕ, l.length = n ∧ (∀ t ∈ l, 4 ≤ t) ∧
      (stageMax j :: l).IsChain (fun t u => 2*u+1 ≤ 3*t) ∧ l.sum = s := by
  induction n generalizing j s with
  | zero =>
    rw [Nat.add_zero] at hi
    have hs : s = 0 := by omega
    exact ⟨[], by simp [hs]⟩
  | succ n ih =>
    have hmax : 2 * stageMax (j+1) + 1 ≤ 3 * stageMax j := by
      have := four_le_stageMax j
      rw [stageMax]; omega
    by_cases stop : s ≤ stageMax (j+1) + n*4
    · have ht : 4 ≤ s - n*4 := by omega
      refine ⟨(s - n*4) :: List.replicate n 4, by simp, ?_, ?_, ?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl | h
        · exact ht
        · exact (List.mem_replicate.mp h).2.ge
      · exact List.IsChain.cons_cons (by omega) (chain_fours n _ ht)
      · rw [List.sum_cons, List.sum_replicate]
        exact Nat.sub_add_cancel (show n*4 ≤ s by omega)
    · have upper : (∑ i ∈ range (j+1+1), stageMax i) + (s - stageMax (j+1)) ≤
          ∑ i ∈ range (j+1+1+n), stageMax i := by
        rw [sum_range_succ, Nat.add_assoc (j+1) 1 n, Nat.add_comm 1 n]
        omega
      obtain ⟨l, len, lb, chain, total⟩ := ih (j+1) _ (by omega) upper
      refine ⟨stageMax (j+1) :: l, by simp [len], ?_, .cons_cons hmax chain, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨four_le_stageMax _, lb⟩
      · rw [List.sum_cons, total]; omega

/-- Every integer budget between the two extremal sums is realized. The list
    runs backwards in time, so `u` is the stage immediately before `t`. -/
theorem stageFill {a h B : ℕ} (hh : 0 < h) (lo : h * (a + 4) ≤ B)
    (hi : B ≤ h*a + ∑ j ∈ range h, stageMax j) :
    ∃ l : List ℕ, l.length = h ∧ l.head? = some 4 ∧ (∀ t ∈ l, 4 ≤ t) ∧
      l.IsChain (fun t u => 2*u+1 ≤ 3*t) ∧ h*a + l.sum = B := by
  obtain _ | n := h
  · omega
  rw [Nat.mul_add] at lo
  have upper : (∑ i ∈ range (0+1), stageMax i) + (B - (n+1)*a - 4) ≤
      ∑ i ∈ range (0+1+n), stageMax i := by
    rw [Nat.zero_add, Nat.add_comm 1 n, sum_range_succ stageMax 0, sum_range_zero]
    have : stageMax 0 = 4 := rfl
    omega
  obtain ⟨l, len, lb, chain, total⟩ := fill_tail 0 n _ (by omega) upper
  refine ⟨4 :: l, by simp [len], rfl, List.forall_mem_cons.mpr ⟨le_rfl, lb⟩, chain, ?_⟩
  rw [List.sum_cons, total]; omega

#check four_le_stageMax
#print axioms four_le_stageMax
#check stageMax_growth
#print axioms stageMax_growth
#check stageFill
#print axioms stageFill
end PartialComposition.Secret
