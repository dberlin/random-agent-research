module

public import QuerySamples
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {A P X : Type} [Fintype P] [Fintype A]

lemma pair_count (a : P → A) {i j : P} (ne : i ≠ j) :
    (Fintype.card A)^2 * #{q : P → A | q i = a i ∧ q j = a j} = Fintype.card (P → A) := by
  have e : (univ.filter fun q : P → A => q i = a i ∧ q j = a j) =
      box {i,j} (fun z => {a z}) := by
    ext q
    simp [box_mem]
  have size : 2 ≤ Fintype.card P := (card_pair ne).symm.le.trans (card_le_univ _)
  rw [e,box_card,card_pair ne,Fintype.card_fun]
  simp only [card_singleton,prod_const_one,one_mul,← pow_add,Nat.add_sub_of_le size]

def pair (a q : P → A) (i j : P) : ℝ :=
  if i ≠ j ∧ q i = a i ∧ q j = a j then 1 else 0

def pairs (a q : P → A) : ℝ := ∑ i, ∑ j, pair a q i j

omit [Fintype A] [Fintype P] in
lemma pair_nn (a q : P → A) (i j : P) : 0 ≤ pair a q i j := by
  unfold pair
  split <;> norm_num

omit [Fintype A] in
lemma pairs_nn (a q : P → A) : 0 ≤ pairs a q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn ..

lemma pair_mean (a : P → A) (i j : P) :
    (Fintype.card A:ℝ)^2 * (∑ q, pair a q i j) ≤ Fintype.card (P → A) := by
  by_cases h : i = j
  · simp [pair,h]
  simp only [pair,ne_eq,h,not_false_eq_true,true_and,sum_boole]
  exact le_of_eq (by exact_mod_cast pair_count a h)

lemma pairs_mean (a : P → A) : (Fintype.card A:ℝ)^2 * (∑ q, pairs a q) ≤
    (Fintype.card P:ℝ)^2 * Fintype.card (P → A) := by
  unfold pairs
  rw [sum_comm,mul_sum]
  have one (i) : (Fintype.card A:ℝ)^2 * (∑ q, ∑ j, pair a q i j) ≤
      (Fintype.card P:ℝ) * Fintype.card (P → A) := by
    rw [sum_comm,mul_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => pair_mean a i j)
  rw [pow_two (Fintype.card P:ℝ),mul_assoc]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => one i)

variable [Fintype X]

/-- Mass of ordered pairs of different matches. Scaling by the alphabet
    size gives the number of spoiled rows in event-conditional units. -/
def charge (μ : X → ℝ) (a : X → P → A) (q : P → A) :=
  ∑ x, μ x * ((Fintype.card A:ℝ) * pairs (a x) q)

lemma charge_nn (μ : X → ℝ) (a : X → P → A) (q : P → A) (nn : ∀ x, 0 ≤ μ x) :
    0 ≤ charge μ a q :=
  sum_nonneg fun x _ => mul_nonneg (nn x) (mul_nonneg (Nat.cast_nonneg _) (pairs_nn ..))

lemma charge_mean (μ : X → ℝ) (a : X → P → A) (nn : ∀ x, 0 ≤ μ x) (unit : ∑ x, μ x = 1) :
    (Fintype.card A:ℝ) * (∑ q, charge μ a q) ≤
      (Fintype.card P:ℝ)^2 * Fintype.card (P → A) := by
  unfold charge
  rw [sum_comm,mul_sum]
  refine le_trans (b:=∑ x, μ x * ((Fintype.card P:ℝ)^2 * Fintype.card (P → A)))
    (sum_le_sum ?_) (by rw [← sum_mul,unit,one_mul])
  intro x _
  rw [← mul_sum,← mul_sum,mul_left_comm,← mul_assoc (Fintype.card A:ℝ),← pow_two]
  exact mul_le_mul_of_nonneg_left (pairs_mean _) (nn x)

end PartialComposition.Quantum.Samples
