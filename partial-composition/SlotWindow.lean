module
public import SlotHalf
public import SlotShape

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset

/-- Capacity of the first `j` entries of the stored, reverse-chronological plan. -/
def saturated (j : ℕ) := ∑ i ∈ range j, stageMax i

private theorem step (j : ℕ) : saturated (j+1) = saturated j + stageMax j :=
  sum_range_succ _ _

private theorem fours (j n : ℕ) : saturated j + n*4 ≤ saturated (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, step]
    have := four_le_stageMax (j+n)
    omega

/-- Unless the last entry is four, every preceding entry was filled to capacity. -/
private theorem last_fill (n j s : ℕ) :
    ∃ (l : List ℕ) (t : ℕ), stageMax j :: plan.fillTail n (stageMax j) s = l ++ [t] ∧
      saturated j + l.sum ≤ saturated (j+l.length) ∧
      (t ≠ 4 → saturated j + l.sum = saturated (j+l.length)) := by
  induction n generalizing j s with
  | zero => exact ⟨[], stageMax j, rfl, by simp, by simp⟩
  | succ n ih =>
    rw [plan.fillTail]
    simp only [show (3 * stageMax j - 1)/2 = stageMax (j+1) from rfl]
    split
    · rename_i stop
      cases n with
      | zero => exact ⟨[stageMax j], s-0*4, rfl, by simp [step], by simp [step]⟩
      | succ n =>
        refine ⟨stageMax j :: (s-(n+1)*4) :: List.replicate n 4, 4, ?_, ?_,
          fun h => (h rfl).elim⟩
        · rw [List.replicate_add]; rfl
        · simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, List.length_cons,
            List.length_replicate]
          have cap := fours (j+1+1) n
          rw [step, step, show j+1+1+n = j+(n+1+1) by omega] at cap
          omega
    · obtain ⟨l,t,eq,cap,full⟩ := ih (j+1) (s-stageMax (j+1))
      refine ⟨stageMax j :: l, t, congrArg (List.cons _) eq, ?_, ?_⟩
      · rw [List.sum_cons, List.length_cons, ← Nat.add_assoc, ← step,
          show j+(l.length+1) = j+1+l.length by omega]
        exact cap
      · rw [List.sum_cons, List.length_cons, ← Nat.add_assoc, ← step,
          show j+(l.length+1) = j+1+l.length by omega]
        exact full

/-- Unspent budget above the best shorter schedule, before the extra stage charge. -/
def excess (N : ℕ) :=
  let j := (plan N).length - 1
  budget N - (j * bits N + saturated j)

theorem first_entry {N : ℕ} (large : 32 ≤ depth N) {l : List ℕ} {t : ℕ}
    (eq : plan N = l ++ [t]) :
    1 ≤ excess N ∧ t = max 4 (excess N - bits N) := by
  obtain ⟨_,_,_,lb,_,total,earlier⟩ := plan_spec (N:=N) (by omega)
  obtain ⟨p,u,v,shape,_⟩ := plan_shape large
  have long := congrArg List.length (eq.symm.trans shape)
  simp only [List.length_append,List.length_cons,List.length_nil] at long
  let n := plan.seek (bits N) (budget N) (4*(depth N+1)) 0 4 (bits N+4)
  obtain ⟨q,w,form,cap,full⟩ := last_fill n 0 (budget N - (n+1)*bits N - 4)
  have same : l ++ [t] = q ++ [w] := eq.symm.trans form
  have rev := congrArg List.reverse same
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at rev
  have heq : l = q := by simpa using congrArg List.reverse rev.2
  subst q
  have hw : w = t := rev.1.symm
  subst w
  have zero : saturated 0 = 0 := by simp [saturated]
  rw [zero, zero_add, zero_add] at cap full
  have low := lb t (by simp [eq])
  have prev : l.length * bits N + saturated l.length < budget N :=
    earlier l.length (by omega) (by simp [eq])
  rw [eq,List.length_append,List.sum_append] at total
  change (l.length+1)*bits N + (l.sum + (t+0)) = budget N at total
  rw [Nat.succ_mul] at total
  simp only [excess,eq,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
  by_cases ht : t = 4
  · omega
  · have := full ht
    omega

/-- Exactly the exceptions to the disjoint-pool allocation, not a sign upper bound. -/
theorem exceptional_window {N : ℕ} (large : 32 ≤ depth N) :
    ¬ Plenty N ↔ 40 ≤ bits N ∧ 1 ≤ excess N ∧
      excess N ≤ bits N + (bits N - 28) / 3 := by
  constructor
  · intro h
    by_contra outside
    apply h
    intro l u t eq
    obtain ⟨pos,last⟩ := first_entry large (l:=l ++ [u]) (t:=t) (by simpa using eq)
    omega
  · rintro ⟨big,pos,small⟩ plenty
    obtain ⟨l,u,t,eq,_⟩ := plan_shape large
    obtain ⟨_,last⟩ := first_entry large (l:=l ++ [u]) (t:=t) (by simpa using eq)
    have := plenty l u t eq
    omega

#check first_entry
#print axioms first_entry
#check exceptional_window
#print axioms exceptional_window
end PartialComposition.Secret.Linear.Slot
