module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {N t r p l : ℕ}

/-- The full price of a transition of radius `r`, in decreasing cost order. -/
def gauge (v : Fin N → ℝ) (r : ℕ) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin N => i.val < r), v i) +
    Real.sqrt (r * ∑ i ∈ univ.filter (fun i : Fin N => r ≤ i.val), v i ^ 2)

/-- Groups of `t` consecutive blocks. The remainder includes the fixed ones
needed to align the two counts, so its length can exceed a full group. -/
structure Groups (N t r p l : ℕ) : Prop where
  step : 0 < t
  level : 0 < p
  room : 2 * p ≤ l + 1
  fit : l * t ≤ N
  last : N < l * t + 2 * t
  low : p * t ≤ r
  high : r < p * t + t

/-- `k` and `k+t` become adjacent layers after fixing the suffix and
requiring agreement within each group. -/
theorem group_counts (k t N : ℕ) (ht : 0 < t) (half : 2*k+t ≤ N) :
    ∃ p l u, Groups N t (k+t) p l ∧ u < t ∧ l*t+u ≤ N ∧
      k = (p-1)*t+u ∧ k+t = p*t+u := by
  let a := k / t
  let u := k % t
  let l := (N-u) / t
  have split : k = a*t+u := by
    rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.mod_add_div k t).symm
  have small : u < t := Nat.mod_lt _ ht
  have fit : l*t ≤ N-u := Nat.div_mul_le_self _ _
  have next : N-u < (l+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self l)
  rw [Nat.add_mul, one_mul] at next
  have room : 2*a+1 ≤ l := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [Nat.add_mul, Nat.mul_assoc, one_mul]; omega
  refine ⟨a+1,l,u,⟨ht,by omega,by omega,by omega,by omega,?_,?_⟩,small,by omega,?_,?_⟩
  all_goals simp only [Nat.add_mul, one_mul, Nat.add_sub_cancel]; omega

private theorem interval_bound {J : Type} (s : Finset (Fin N)) (f : Fin N → ℝ)
    (B : Finset J) (start : J → ℕ) (c : ℕ) (g : J → ℝ) (pos : ∀ j, 0 ≤ g j)
    (cover : ∀ i ∈ s, ∃ j ∈ B, start j ≤ i.val ∧ i.val < start j + c ∧ f i ≤ g j) :
    ∑ i ∈ s, f i ≤ (c : ℝ) * ∑ j ∈ B, g j := by
  let slot (i : Fin N) (j : J) := if start j ≤ i.val ∧ i.val < start j+c then g j else 0
  have bound (i : Fin N) (hi : i ∈ s) : f i ≤ ∑ j ∈ B, slot i j := by
    obtain ⟨j,hj,lo,up,h⟩ := cover i hi
    apply le_trans _ (single_le_sum (f := slot i) (fun k _ => ?_) hj)
    · simpa only [slot, ite_eq_left (And.intro lo up)] using h
    · unfold slot; split <;> simp [pos]
  refine (sum_le_sum bound).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  let I := s.filter fun i => start j ≤ i.val ∧ i.val < start j+c
  have card : I.card ≤ c := by
    rw [← card_range c]
    refine card_le_card_of_injOn (fun i => i.val - start j) ?_ ?_
    · intro i hi
      obtain ⟨lo,up⟩ := (mem_filter.mp hi).2
      exact mem_range.mpr (by change i.val - start j < c; omega)
    · intro i hi k hk eq
      have a := (mem_filter.mp hi).2.1
      have b := (mem_filter.mp hk).2.1
      apply Fin.ext; dsimp at eq; omega
  unfold slot
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (pos j)

namespace Groups
variable (G : Groups N t r p l)

include G in
theorem levels : p ≤ l := by have := G.level; have := G.room; omega

include G in
theorem nonempty : 0 < N :=
  (Nat.mul_pos (G.level.trans_le G.levels) G.step).trans_le G.fit

/-- The cheapest coordinate in each full group. -/
def endpoint (G : Groups N t r p l) (j : Fin l) : Fin N :=
  ⟨(j.val+1)*t-1, by
    have h : (j.val+1)*t ≤ N := (Nat.mul_le_mul_right t j.isLt).trans G.fit
    have pos : 0 < (j.val+1)*t := Nat.mul_pos (Nat.succ_pos j.val) G.step
    omega⟩

theorem ordered : Monotone G.endpoint := by
  intro i j h
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right t (Nat.succ_le_succ (show i.val ≤ j.val from h))) 1

include G in
private theorem bucket (i : Fin N) : i.val / t * t ≤ i.val ∧ i.val < i.val / t * t + t := by
  exact ⟨Nat.div_mul_le_self _ _, by
    rw [← Nat.succ_mul]; exact (Nat.div_lt_iff_lt_mul G.step).mp (Nat.lt_succ_self _)⟩

theorem leading (v : Fin N → ℝ) (pos : ∀ i, 0 ≤ v i) (order : Antitone v) :
    ∑ i ∈ univ.filter (fun i : Fin N => i.val < r), v i ≤
      (t : ℝ) * (v ⟨0,G.nonempty⟩ + ∑ j ∈ univ.filter (fun j : Fin l => j.val < p), v (G.endpoint j)) := by
  let b (j : Option (Fin l)) := j.elim 0 (fun i => (i.val+1)*t)
  let w (j : Option (Fin l)) := j.elim (v ⟨0,G.nonempty⟩) (fun i => v (G.endpoint i))
  rw [add_sum_eq_sum_insertNone]
  refine interval_bound _ _ _ b t w (fun j => by cases j <;> exact pos _) ?_
  intro i hi
  have lt := (mem_filter.mp hi).2
  obtain ⟨lo,up⟩ := G.bucket i
  have small : i.val / t < p+1 := (Nat.div_lt_iff_lt_mul G.step).mpr (by
    rw [Nat.succ_mul]; exact lt.trans G.high)
  cases he : i.val / t with
  | zero =>
    rw [he,zero_mul] at up
    exact ⟨none,none_mem_insertNone,Nat.zero_le _,up,order (show (⟨0,G.nonempty⟩ : Fin N) ≤ i from Nat.zero_le _)⟩
  | succ a =>
    have := G.levels
    let j : Fin l := ⟨a, by omega⟩
    rw [he] at lo up
    refine ⟨some j,some_mem_insertNone.mpr (mem_filter.mpr ⟨mem_univ _,by change a < p; omega⟩),
      lo,up,order (show G.endpoint j ≤ i from ?_)⟩
    change (a+1)*t-1 ≤ i.val
    omega

theorem trailing (v : Fin N → ℝ) (pos : ∀ i, 0 ≤ v i) (order : Antitone v) :
    ∑ i ∈ univ.filter (fun i : Fin N => r ≤ i.val), v i ^ 2 ≤
      2 * (t : ℝ) * ∑ j ∈ univ.filter (fun j : Fin l => p ≤ j.val+1), v (G.endpoint j) ^ 2 := by
  rw [show 2 * (t : ℝ) = ((2*t : ℕ) : ℝ) by simp]
  refine interval_bound _ _ _ (fun j => (j.val+1)*t) (2*t) _ (fun _ => sq_nonneg _) ?_
  intro i hi
  have big : p ≤ i.val / t := (Nat.le_div_iff_mul_le G.step).mpr
    (G.low.trans (mem_filter.mp hi).2)
  let a := min (i.val / t) l
  have pa : p ≤ a := le_min big G.levels
  have al : a ≤ l := min_le_right _ _
  have pa' := G.level
  let j : Fin l := ⟨a-1,by omega⟩
  have eq : j.val + 1 = a := Nat.sub_add_cancel (by omega)
  have lo : (j.val+1)*t ≤ i.val := by
    rw [eq]; exact (Nat.mul_le_mul_right t (min_le_left _ _)).trans (G.bucket i).1
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact pa⟩,lo,?_,?_⟩
  · rw [eq]; unfold a
    rcases le_total (i.val / t) l with h | h
    · rw [min_eq_left h]; have := (G.bucket i).2; omega
    · rw [min_eq_right h]; exact i.isLt.trans G.last
  · exact pow_le_pow_left₀ (pos _) (order (show G.endpoint j ≤ i from
      (Nat.sub_le _ 1).trans lo)) 2

end Groups
#check group_counts
#print axioms group_counts
#check Groups.leading
#print axioms Groups.leading
#check Groups.trailing
#print axioms Groups.trailing
end PartialComposition.Weighted
