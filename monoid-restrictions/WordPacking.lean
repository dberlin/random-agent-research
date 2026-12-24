module

public import Aligned

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset

variable {I M : Type} [Fintype I] [DecidableEq I] [Monoid M]

/-- Write a word after the occupied prefix, padding the remaining slots with
inactive identities. The old prefix is preserved pointwise for every input. -/
private theorem writeWord (w : List (I × (Bool → M))) (n d : ℕ) (hd : w.length ≤ d)
    (o : ℕ → I) (A : Finset ℕ) (u : ℕ → Bool → M) (hA : A ⊆ range n) :
    ∃ (o' : ℕ → I) (A' : Finset ℕ) (v : ℕ → Bool → M), A' ⊆ range (n+d) ∧
      (∀ i, (A'.filter fun p => o' p = i).card ≤
        (A.filter fun p => o p = i).card + (w.map Prod.fst).count i) ∧
      (∀ (x : I → Bool) p, p < n → siteFactor o' (· ∈ A') v (bits x) p =
        siteFactor o (· ∈ A) u (bits x) p) ∧
      ∀ x : I → Bool, (w.map fun r => r.2 (x r.1)).prod = interval o' A' v x n d := by
  induction w generalizing n d o A u with
  | nil =>
    let v := fun p => if p < n then u p else fun _ => (1 : M)
    refine ⟨o,A,v,hA.trans (range_mono (Nat.le_add_right n d)),by simp,?_,?_⟩
    · intro x p hp
      simp [siteFactor,v,hp]
    intro x
    simp only [List.map_nil,List.prod_nil,interval,piece,Nat.add_sub_cancel_left]
    symm
    apply List.prod_eq_one
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    simp [siteFactor,v,not_lt.mpr (List.mem_range'_1.mp hp).1]
  | cons r w ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      let o₁ := fun p => if p = n then r.1 else o p
      let u₁ := fun p => if p = n then r.2 else u p
      have fresh : n ∉ A := fun h => lt_irrefl n (mem_range.mp (hA h))
      have sub : insert n A ⊆ range (n+1) := by
        rw [range_add_one]
        exact insert_subset_insert n hA
      obtain ⟨o',A',v,bound,cost,keep,prod⟩ :=
        ih (n+1) d (by simpa using hd) o₁ (insert n A) u₁ sub
      refine ⟨o',A',v,by rwa [show n + d.succ = n+1+d by omega],?_,?_,?_⟩
      · intro i
        apply (cost i).trans
        have same : (A.filter fun p => o₁ p = i) = A.filter fun p => o p = i := by
          apply filter_congr
          intro p hp
          simp [o₁,ne_of_lt (mem_range.mp (hA hp))]
        rw [filter_insert,same]
        by_cases e : r.1 = i <;> simp [o₁,e,fresh]
        omega
      · intro x p hp
        rw [keep x p (by omega)]
        simp [siteFactor,o₁,u₁,ne_of_lt hp]
      intro x
      have head : siteFactor o' (· ∈ A') v (bits x) n = r.2 (x r.1) := by
        rw [keep x n (by omega)]
        simp [siteFactor,bits,o₁,u₁]
      rw [List.map_cons,List.prod_cons,prod x]
      simp only [interval,piece,Nat.add_sub_cancel_left,List.range'_succ,List.map_cons,
        List.prod_cons,head]

/-- Pack words in list order into aligned, disjoint intervals. Each occurrence
costs one active position, even when several occurrences have the same owner. -/
theorem packWords [Nonempty I] (ws : List (List (I × (Bool → M)))) {K : ℕ} (hk : 0 < K) :
    ∃ N, K ∣ N ∧ N ≤ (ws.map List.length).sum + ws.length*K ∧
      ∃ (owner : ℕ → I) (active : Finset ℕ) (u : ℕ → Bool → M), active ⊆ range N ∧
        (∀ i, (active.filter fun p => owner p = i).card ≤ (ws.flatten.map Prod.fst).count i) ∧
        ∀ w ∈ ws, ∃ a d, K ∣ a ∧ K ∣ d ∧ a+d ≤ N ∧
          ∀ x : I → Bool, (w.map fun r => r.2 (x r.1)).prod = interval owner active u x a d := by
  induction ws using List.reverseRecOn with
  | nil =>
    exact ⟨0,dvd_zero _,by simp,fun _ => Classical.ofNonempty,∅,fun _ _ => 1,by simp⟩
  | append_singleton ws w ih =>
    obtain ⟨n,kn,size,o,A,u,sub,cost,words⟩ := ih
    let d := K * ((w.length + K - 1) / K)
    have bounds : w.length ≤ d ∧ d ≤ w.length + K := by
      have := Nat.mod_add_div (w.length + K - 1) K
      have := Nat.mod_lt (w.length + K - 1) hk
      unfold d
      omega
    obtain ⟨o',A',v,sub',cost',keep,prod⟩ := writeWord w n d bounds.1 o A u sub
    have kd : K ∣ d := dvd_mul_right _ _
    refine ⟨n+d,dvd_add kn kd,?_,o',A',v,sub',?_,?_⟩
    · simp [Nat.add_mul]
      omega
    · intro i
      apply (cost' i).trans
      simpa [List.count_append] using Nat.add_le_add_right (cost i) ((w.map Prod.fst).count i)
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨a,b,ka,kb,hab,eq⟩ := words z hz
      refine ⟨a,b,ka,kb,by omega,?_⟩
      intro x
      rw [eq x]
      unfold interval piece
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      have := (List.mem_range'_1.mp hp).2
      exact (keep x p (by omega)).symm
    · obtain rfl := List.mem_singleton.mp hz
      exact ⟨n,d,kn,kd,le_rfl,prod⟩

#print axioms packWords
end MonoidRestrictions.Physical
