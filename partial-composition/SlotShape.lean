module
public import LinearPlan
public import LinearCapacity

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset

private theorem overhead {d : ℕ} (hd : 32 ≤ d) :
    2 * ((1 + 4*(d+1) + 4) * (d+11) + 65) + 67 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; nlinarith

private theorem sum_max (n : ℕ) : ∑ i ∈ range n, stageMax i ≤ 4 * stageMax n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, stageMax]
    have := four_le_stageMax n
    omega

/-- The prefix cannot exceed the saturated prefix, and the final two entries
    obey the same adjacent-stage inequality. -/
private theorem prefix_cap {j t u v : ℕ} {l : List ℕ} (ht : t ≤ stageMax j)
    (chain : (t :: (l ++ [u,v])).IsChain (fun a b => 2*b+1 ≤ 3*a)) :
    (∑ i ∈ range j, stageMax i) + (t :: l).sum ≤
      ∑ i ∈ range (j + (t :: l).length), stageMax i ∧ 2*v+1 ≤ 3*u := by
  induction l generalizing j t with
  | nil =>
    rw [List.length_cons, List.length_nil, sum_range_succ]
    exact ⟨Nat.add_le_add_left ht _, (List.isChain_cons_cons.mp
      (List.isChain_cons_cons.mp chain).2).1⟩
  | cons x l ih =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    have hx : x ≤ stageMax (j+1) := by rw [stageMax]; omega
    obtain ⟨cap, last⟩ := ih hx rest
    rw [sum_range_succ, Nat.add_assoc j 1, Nat.add_comm 1 (x :: l).length] at cap
    rw [List.length_cons, List.sum_cons]
    exact ⟨by omega, last⟩

/-- Stopping before the last two entries would leave both of them equal to four. -/
private theorem fill_shape (j n s : ℕ) :
    ∃ (l : List ℕ) (u v : ℕ), plan.fillTail (n+2) (stageMax j) s = l ++ [u,v] ∧
      (u ≠ 4 → (stageMax j :: l).Pairwise (· < ·)) := by
  induction n generalizing j s with
  | zero =>
    simp only [plan.fillTail]
    split
    · exact ⟨[], _, 4, rfl, fun _ => by simp⟩
    · split <;> exact ⟨[], _, _, rfl, fun _ => by simp⟩
  | succ n ih =>
    rw [plan.fillTail]
    split
    · refine ⟨(s - (n+2)*4) :: List.replicate n 4, 4, 4, ?_, fun h => (h rfl).elim⟩
      rw [List.replicate_add]
      rfl
    · obtain ⟨l, u, v, eq, pw⟩ := ih (j+1) (s - stageMax (j+1))
      refine ⟨stageMax (j+1) :: l, u, v, congrArg (List.cons _) eq, fun hu => ?_⟩
      have lt : stageMax j < stageMax (j+1) := by
        have := four_le_stageMax j
        rw [stageMax]; omega
      exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨lt,
        fun x hx => lt.trans ((List.pairwise_cons.mp (pw hu)).1 x hx)⟩, pw hu⟩

theorem plan_shape {N : ℕ} (large : 32 ≤ depth N) :
    ∃ (l : List ℕ) (u v : ℕ), plan N = l ++ [u,v] ∧ l ≠ [] ∧
      l.Pairwise (· < ·) ∧ budget N ≤ 32*u := by
  obtain ⟨_, len, _, _, chain, total, earlier⟩ := plan_spec (N := N) (by omega)
  have room : 2 * (((plan N).length + 4) * bits N + 65) ≤ budget N := by
    have nz : Nat.log 2 N ≠ 0 := by intro h; simp [depth, h] at large
    have cap := (overhead large).trans (Nat.pow_log_le_self 2 nz)
    have := Nat.mul_le_mul (Nat.add_le_add_right len 4) (bits_bound N)
    unfold budget
    omega
  rw [Nat.add_mul] at room
  have long : 9 < (plan N).sum := by omega
  generalize hn : plan.seek (bits N) (budget N) (4*(depth N+1)) 0 4 (bits N+4) = n
  have hp : plan N = 4 :: plan.fillTail n 4 (budget N - (n+1)*bits N - 4) := by
    simp only [plan, hn]
  rw [hp, List.sum_cons] at long
  obtain _ | _ | n := n
  · simp [plan.fillTail] at long
  · rw [plan.fillTail] at long
    split at long <;> simp [plan.fillTail] at long
    omega
  obtain ⟨l, u, v, eq, pw⟩ := fill_shape 0 n (budget N - (n+2+1)*bits N - 4)
  have shape : plan N = (4 :: l) ++ [u,v] := hp.trans (congrArg (List.cons 4) eq)
  rw [shape] at chain
  obtain ⟨cap, last⟩ := prefix_cap (j := 0) (l := l) (t := 4) (u := u) (v := v) le_rfl chain
  rw [sum_range_zero, zero_add, zero_add] at cap
  have geo := sum_max (4 :: l).length
  rw [shape, List.length_append] at earlier total room
  rw [List.sum_append] at total
  have short := earlier ((4 :: l).length+1) (by omega) (by simp)
  rw [sum_range_succ] at short
  have step : ((4 :: l).length+2)*bits N = ((4 :: l).length+1)*bits N + bits N :=
    Nat.succ_mul _ _
  change ((4 :: l).length+2)*bits N + ((4 :: l).sum + (u+v)) = budget N at total
  change 2 * (((4 :: l).length+2)*bits N + 4*bits N + 65) ≤ budget N at room
  -- A shorter plan would fit if the last two entries and one stage's bits
  -- did not together exceed the next saturated entry.
  have next : stageMax (4 :: l).length < bits N + u + v := by omega
  have bound : budget N ≤ 32*u := by omega
  exact ⟨4 :: l, u, v, shape, List.cons_ne_nil _ _, pw (by omega), bound⟩

#check plan_shape
#print axioms plan_shape
end PartialComposition.Secret.Linear.Slot
