module
public import LinearSchedule

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

namespace plan

/-- Scan lengths `j+1` upwards, carrying the last maximum `t` and total capacity `c`. -/
def seek (a B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, j, _, _ => j
  | fuel+1, j, t, c =>
    if B ≤ c then j else
      let u := (3*t-1)/2
      seek a B fuel (j+1) u (c+a+u)

/-- Saturate a stage only after reserving four for every later entry. -/
def fillTail : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, t, s =>
    let u := (3*t-1)/2
    if s ≤ u + n*4 then (s - n*4) :: List.replicate n 4
    else u :: fillTail n u (s-u)

end plan
open plan

/-- Compute the least feasible length, then spend the remaining budget on its tail. -/
def plan (N : ℕ) : List ℕ :=
  let a := bits N
  let B := budget N
  let n := seek a B (4*(depth N+1)) 0 4 (a+4)
  4 :: fillTail n 4 (B - (n+1)*a - 4)

private theorem seek_eq {a B m : ℕ}
    (hi : B ≤ (m+1)*a + ∑ i ∈ range (m+1), stageMax i)
    (earlier : ∀ h : ℕ, 0 < h → h < m+1 → h*a + ∑ i ∈ range h, stageMax i < B)
    (fuel j : ℕ) (start : j ≤ m) (room : m ≤ j+fuel) :
    seek a B fuel j (stageMax j) ((j+1)*a + ∑ i ∈ range (j+1), stageMax i) = m := by
  induction fuel generalizing j with
  | zero => rw [seek]; omega
  | succ fuel ih =>
    rw [seek]
    rcases start.eq_or_lt with rfl | lt
    · rw [ite_eq_left hi]
    · rw [ite_eq_right (not_le.mpr (earlier (j+1) (by omega) (by omega)))]
      have next := ih (j+1) lt (by omega)
      rw [sum_range_succ stageMax (j+1), Nat.succ_mul (j+1), ← Nat.add_assoc,
        Nat.add_right_comm ((j+1)*a) a] at next
      exact next

/-- Bound the tail of any witness by the constant and saturated tails. -/
private theorem tail_bounds {t : ℕ} {l : List ℕ} (j : ℕ) (top : t ≤ stageMax j)
    (lb : ∀ u ∈ l, 4 ≤ u) (chain : (t :: l).IsChain (fun u v => 2*v+1 ≤ 3*u)) :
    l.length*4 ≤ l.sum ∧
      (∑ i ∈ range (j+1), stageMax i) + l.sum ≤ ∑ i ∈ range (j+1+l.length), stageMax i := by
  induction l generalizing t j with
  | nil => simp
  | cons u l ih =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨hu, lower⟩ := List.forall_mem_cons.mp lb
    have up : u ≤ stageMax (j+1) := by rw [stageMax]; omega
    obtain ⟨lo, hi⟩ := ih (j+1) up lower rest
    rw [sum_range_succ stageMax (j+1), Nat.add_assoc (j+1) 1, Nat.add_comm 1 l.length] at hi
    rw [List.length_cons, List.sum_cons]
    omega

private theorem chain_fours (n t : ℕ) (ht : 4 ≤ t) :
    (t :: List.replicate n 4).IsChain (fun u v => 2*v+1 ≤ 3*u) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons_cons (by omega) (ih 4 le_rfl)

private theorem fillTail_spec (j n s : ℕ) (lo : n*4 ≤ s)
    (hi : (∑ i ∈ range (j+1), stageMax i) + s ≤ ∑ i ∈ range (j+1+n), stageMax i) :
    let l := fillTail n (stageMax j) s
    l.length = n ∧ (∀ t ∈ l, 4 ≤ t) ∧
      (stageMax j :: l).IsChain (fun t u => 2*u+1 ≤ 3*t) ∧ l.sum = s := by
  induction n generalizing j s with
  | zero =>
    rw [Nat.add_zero] at hi
    simp [fillTail, show s = 0 by omega]
  | succ n ih =>
    have hmax : 2 * stageMax (j+1) + 1 ≤ 3 * stageMax j := by
      have := four_le_stageMax j
      rw [stageMax]; omega
    simp only [fillTail, show (3 * stageMax j - 1)/2 = stageMax (j+1) from rfl]
    split
    · have ht : 4 ≤ s - n*4 := by omega
      refine ⟨by simp, List.forall_mem_cons.mpr ⟨ht, ?_⟩,
        .cons_cons (by omega) (chain_fours n _ ht), ?_⟩
      · exact fun _ h => (List.mem_replicate.mp h).2.ge
      · rw [List.sum_cons, List.sum_replicate]
        exact Nat.sub_add_cancel (show n*4 ≤ s by omega)
    · have upper : (∑ i ∈ range (j+1+1), stageMax i) + (s - stageMax (j+1)) ≤
          ∑ i ∈ range (j+1+1+n), stageMax i := by
        rw [sum_range_succ, Nat.add_assoc (j+1) 1 n, Nat.add_comm 1 n]
        omega
      obtain ⟨len, lb, chain, total⟩ := ih (j+1) _ (by omega) upper
      refine ⟨by simp [len], List.forall_mem_cons.mpr ⟨four_le_stageMax _, lb⟩,
        .cons_cons hmax chain, ?_⟩
      rw [List.sum_cons, total]; omega

theorem plan_spec {N : ℕ} (large : 16 ≤ depth N) :
    let l := plan N
    0 < l.length ∧ l.length ≤ 1 + 4*(depth N + 1) ∧
      l.head? = some 4 ∧ (∀ t ∈ l, 4 ≤ t) ∧ l.IsChain (fun t u => 2*u+1 ≤ 3*t) ∧
      l.length * bits N + l.sum = budget N ∧
      ∀ h : ℕ, 0 < h → h < l.length → h*bits N + ∑ j ∈ range h, stageMax j < budget N := by
  obtain ⟨_ | ⟨t, l⟩, _, bound, head, lb, chain, total, earlier⟩ := schedule large
  · contradiction
  simp only [List.head?_cons, Option.some.injEq] at head
  subst t
  simp only [List.length_cons, List.sum_cons] at bound total earlier
  obtain ⟨lo, hi⟩ := tail_bounds 0 (by rfl) (List.forall_mem_cons.mp lb).2 chain
  obtain ⟨len, lower, links, sum⟩ := fillTail_spec 0 _ _ lo hi
  rw [stageMax] at len lower links sum
  rw [Nat.zero_add, Nat.add_comm 1 l.length, sum_range_succ stageMax 0, sum_range_zero,
    zero_add, stageMax] at hi
  have cap : budget N ≤ (l.length+1)*bits N + ∑ i ∈ range (l.length+1), stageMax i := by
    omega
  have found := seek_eq cap earlier (4*(depth N+1)) 0 (by omega) (by omega)
  rw [sum_range_succ stageMax 0, sum_range_zero, zero_add, stageMax, one_mul] at found
  have rem : budget N - (l.length+1)*bits N - 4 = l.sum := by omega
  simp only [plan, found, rem, List.length_cons, List.sum_cons, len, sum]
  exact ⟨Nat.succ_pos _, bound, rfl, List.forall_mem_cons.mpr ⟨le_rfl, lower⟩,
    links, total, earlier⟩

#check plan
#print axioms plan
#check plan_spec
#print axioms plan_spec
end PartialComposition.Secret.Linear
