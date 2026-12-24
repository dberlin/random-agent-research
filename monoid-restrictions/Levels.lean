module

public import GroupCube
public import Width
public import GrowthCost
import Mathlib.Data.List.FinRange

@[expose] public section
namespace MonoidRestrictions
open Finset Physical

private theorem split_cost {I : Type} [Fintype I] [DecidableEq I] (w : List I) (t : ℕ) :
    Fintype.card I ≤ w.length / (t+1) + (univ.filter fun i => w.count i ≤ t).card := by
  let H := univ.filter fun i => ¬ w.count i ≤ t
  have all : ∑ i, w.count i = w.length := by
    clear H
    induction w with
    | nil => simp
    | cons i w ih => simp [List.count_cons,sum_add_distrib,ih]
  have high : H.card ≤ w.length / (t+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),← all]
    calc
      _ = ∑ _i ∈ H, (t+1) := by simp
      _ ≤ ∑ i ∈ H, w.count i := sum_le_sum fun i hi => Nat.lt_of_not_ge (mem_filter.mp hi).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have eq := card_filter_add_card_filter_not (s := univ) (fun i => w.count i ≤ t)
  rw [card_univ] at eq
  unfold H at high
  omega

namespace Width
local notation "A₅" => alternatingGroup (Fin 5)

private theorem asWord {I X : Type} (ls : List (Level I X)) :
    ∃ w : Word I X Cascade, (sites w).length = 4 * ls.length ∧
      ∀ x, value x w = product x (compile ls) := by
  refine ⟨(compile ls).map Sum.inr,?_,?_⟩
  · have names (l : List (Read I X)) : sites (M := Cascade) (l.map Sum.inr) = l.map Prod.fst := by
      induction l with
      | nil => rfl
      | cons r l ih => exact congrArg (List.cons r.1) ih
    rw [names,List.length_map,(simulation ls).1]
  · intro x; rw [value,List.map_map]; rfl

/-- The level cost, not the number of distinct queried letters. Even a level
with four different addresses needs only four reads in the simulation. -/
theorem lower : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (f : A₅ → Bool), (∃ g h, f g ≠ f h) → ∀ (ls : List (Level (Fin n) A₅))
      (initial : State) (out : State → Bool),
      (∀ x, out (execute x ls initial) = f ((List.ofFn x).prod)) →
      c * n * Real.sqrt (Real.log n) ≤ (ls.length : ℝ) := by
  classical
  let Q := Fintype.card Cascade
  let A := 144*(12*12+12+5)*Q
  have pos : 0 < Q := Fintype.card_pos
  have ap : 32 ≤ A := by unfold A; omega
  obtain ⟨c,hc,n₀,rate⟩ := growth_cost A (64*Q) Q (by omega) (by omega) pos
  refine ⟨c/4,by positivity,n₀,?_⟩
  intro n hn f live ls initial out computes
  obtain ⟨w,len,eval⟩ := asWord ls
  have work : c * n * Real.sqrt (Real.log n) ≤ ((4 * ls.length : ℕ) : ℝ) := by
    apply rate n hn
    intro t ht
    let S := univ.filter fun i : Fin n => (sites w).count i ≤ t
    let R := A*t^2*Q^t
    have scale : 32*t ≤ R := calc
      _ ≤ A*t := Nat.mul_le_mul_right _ ap
      _ ≤ A*t^2 := Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ ht)
      _ ≤ R := Nat.le_mul_of_pos_right _ (pow_pos pos _)
    have small : S.card < [w].length * R^(64*Q*t) := by
      refine product_bound (l := List.finRange n) [w] (by simp) (n := 5) (e := 12) (p := 5)
        Cascade.power_law (by decide) (by decide) (by decide) f (primeTestA5 f live) ht
        rfl scale le_rfl S (fun _ => 1) (List.nodup_finRange n) (fun i _ => List.mem_finRange i) ?_ ?_
      · intro i hi
        simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_eq_countP,
          Bool.beq_eq_decide_eq] using (mem_filter.mp hi).2
      intro x y _ _ same
      have eq : product x (compile ls) = product y (compile ls) := by
        simpa only [List.map_singleton,List.singleton_inj,eval] using same
      have state := congrArg (fun a : Cascade => (a.act (fun _ => initial,initial)).2) eq
      simp only [(simulation ls).2] at state
      rw [← List.ofFn_eq_map,← List.ofFn_eq_map,← computes,← computes,state]
    simp only [List.length_singleton,one_mul] at small
    have budget := split_cost (sites w) t
    rw [Fintype.card_fin,len] at budget
    apply budget.trans
    apply Nat.add_le_add_left
    simpa only [S,List.count_eq_countP,Bool.beq_eq_decide_eq] using small.le
  push_cast at work
  linarith

#print axioms lower
end Width
end MonoidRestrictions
