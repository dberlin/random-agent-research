module

public import DenseHCWord

@[expose] public section

namespace DenseHC.Factor.Circuit
open scoped Classical
open Finset

/-- At depth k a balanced binary counter has width k+1. The sum of all adder
widths is linear in the number of leaves, including the final comparison. -/
def treeCost : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * treeCost k + 5 * (k+1)

theorem treeCost_eq (k : ℕ) : treeCost k + 5 * (k + 2) = 10 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [treeCost,pow_succ]; omega

theorem width_le (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

theorem choose_width (m : ℕ) : ∃ k : ℕ, m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m + 1 ∧ k ≤ m := by
  have ex : ∃ k : ℕ, m ≤ 2 ^ k := ⟨m,by have := width_le m; omega⟩
  let k := Nat.find ex
  have cap : k ≤ m := Nat.find_min' ex (by have := width_le m; omega)
  refine ⟨k,Nat.find_spec ex,?_,cap⟩
  cases he : k with
  | zero => simp
  | succ i =>
    have less : 2 ^ i < m := by
      by_contra! h
      have small : k ≤ i := Nat.find_min' ex h
      omega
    rw [pow_succ]; omega

variable {X I : Type} {S : Env X}

noncomputable def count (s : Finset I) (p : I → Test X) :=
  fun x => ∑ i ∈ s, bit (p i x)

theorem count_filter (s : Finset I) (p : I → Test X) (x : X) :
    count s p x = (s.filter fun i => p i x).card := by simp [count,bit]

private theorem take_leaves (s : Finset I) (m : ℕ) (le : m ≤ s.card) :
    ∃ A ⊆ s, A.card = m := by
  induction s using Finset.induction_on generalizing m with
  | empty => exact ⟨∅,fun _ h => h,le_antisymm (Nat.zero_le _) le⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at le
    cases m with
    | zero => exact ⟨∅,empty_subset _,rfl⟩
    | succ m =>
      obtain ⟨A,sub,size⟩ := ih m (Nat.le_of_succ_le_succ le)
      refine ⟨insert i A,fun _ h => mem_insert.mpr ((mem_insert.mp h).imp_right (fun e => sub e)),?_⟩
      rw [card_insert_of_notMem (fun e => hi (sub e)),size]

theorem count_tree (ready : Ready S) (p : I → Test X) (s : Finset I)
    (hp : ∀ i ∈ s, Wire S (p i)) (k : ℕ) (fit : s.card ≤ 2 ^ k) :
    ∃ T, Spent S T (treeCost k) ∧ Word T (k + 1) (count s p) := by
  induction k generalizing S s with
  | zero =>
    rw [pow_zero] at fit
    rcases s.eq_empty_or_nonempty with he|hn
    · subst s
      exact ⟨S,Spent.same _,(constant ready 0 (by decide : 0 < 2 ^ 1)).eq (by simp [count])⟩
    · have eq := card_eq_one.mp (le_antisymm fit (card_pos.mpr hn))
      obtain ⟨i,hi⟩ := eq
      subst s
      exact ⟨S,Spent.same _,(hp i (mem_singleton_self _)).word.eq (by simp [count])⟩
  | succ k ih =>
    obtain ⟨A,sub,ca⟩ := take_leaves s (min s.card (2 ^ k)) (min_le_left _ _)
    let B := s \ A
    have cb : B.card ≤ 2 ^ k := by
      rw [pow_succ] at fit
      unfold B
      rw [card_sdiff_of_subset sub]; omega
    obtain ⟨T,t,wa⟩ := ih ready A (fun i hi => hp i (sub hi)) (ca.le.trans (min_le_right _ _))
    obtain ⟨U,u,wb⟩ := ih (ready.save t) B (fun i hi =>
      (hp i (mem_sdiff.mp hi).1).save t) cb
    obtain ⟨W,w,out⟩ := (wa.save u).add wb ((ready.save t).save u)
    refine ⟨W,(t.thenPay u).join w (by rw [treeCost]; omega),out.eq ?_⟩
    intro x
    unfold count B
    rw [add_comm,sum_sdiff sub]

theorem popcount (ready : Ready S) (p : I → Test X) (s : Finset I)
    (hp : ∀ i ∈ s, Wire S (p i)) {k : ℕ} (fit : s.card ≤ 2 ^ k) :
    ∃ T, Spent S T (20 * s.card + 10) ∧ Word T (k + 1) (count s p) := by
  obtain ⟨j,fit',cap,_⟩ := choose_width s.card
  let i := min j k
  have bound : s.card ≤ 2 ^ i := by
    unfold i
    rcases le_total j k with h|h
    · rw [min_eq_left h]; exact fit'
    · rw [min_eq_right h]; exact fit
  obtain ⟨T,t,out⟩ := count_tree ready p s hp i bound
  have le : 2 ^ i ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  exact ⟨T,t.le (by have := treeCost_eq i; omega),out.pad (ready.save t) (Nat.succ_le_succ (min_le_right _ _))⟩

theorem threshold (ready : Ready S) (p : I → Test X) (s : Finset I)
    (hp : ∀ i ∈ s, Wire S (p i)) (m : ℕ) :
    ∃ T, Spent S T (24 * s.card + 14) ∧ Wire T (fun x => m ≤ count s p x) := by
  by_cases le : m ≤ s.card
  · have fit := width_le s.card
    obtain ⟨T,t,w⟩ := popcount ready p s hp (Nat.le_of_succ_le fit)
    have pow : m < 2 ^ (s.card + 1) := by rw [pow_succ]; omega
    have c := constant (ready.save t) m pow
    obtain ⟨U,u,h⟩ := c.le w (ready.save t)
    exact ⟨U,t.join u (by omega),h⟩
  · refine ⟨S,(Spent.same _).le (Nat.zero_le _),ready.2.eq ?_⟩
    intro x
    rw [count_filter]
    exact iff_of_false id fun h => le (h.trans (card_filter_le _ _))

/-- A fixed real threshold costs no gates for arithmetic on reals. Only its
rounded integer cutoff is used in the comparison. -/
theorem threshold_real (ready : Ready S) (p : I → Test X) (s : Finset I)
    (hp : ∀ i ∈ s, Wire S (p i)) (a : ℝ) :
    ∃ T, Spent S T (24 * s.card + 14) ∧ Wire T (fun x => a ≤ (count s p x : ℝ)) := by
  obtain ⟨T,t,w⟩ := threshold ready p s hp ⌈a⌉₊
  exact ⟨T,t,w.eq fun _ => Nat.ceil_le⟩

theorem threshold_size [Fintype I] (ready : Ready S) (p : X → I → Prop)
    (hp : ∀ i, Wire S (fun x => p x i)) (a : ℝ) :
    ∃ T, Spent S T (24 * Fintype.card I + 14) ∧ Wire T (fun x => a ≤ size (p x)) := by
  obtain ⟨T,t,w⟩ := threshold_real ready (fun i x => p x i) univ (fun i _ => hp i) a
  refine ⟨T,t,w.eq ?_⟩
  intro x
  rw [count_filter,size,Nat.card_eq_fintype_card,Fintype.card_subtype]

end DenseHC.Factor.Circuit
