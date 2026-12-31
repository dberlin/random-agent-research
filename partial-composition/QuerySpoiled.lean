module

public import QueryUnique
public import QueryLabels
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {X A J : Type} [Fintype A] [Fintype J] {μ : X → ℝ}
  {a : X → Bool × J → A} {q : Bool × J → A}

def weight (μ : X → ℝ) (a : X → Bool × J → A) (q : Bool × J → A) (i : Bool × J) (x : X) :=
  μ x * (if q i = a x i then (Fintype.card A:ℝ) else 0)

lemma lost (nn : ∀ x, 0 ≤ μ x) (b : Bool) (x : X) :
    (∑ j, weight μ a q (b,j) x) -
      (∑ j, if result a q x = some b then weight μ a q (b,j) x else 0) ≤
      μ x * ((Fintype.card A:ℝ) * pairs (a x) q) := by
  have row (i : Bool × J) : 0 ≤ ∑ k, pair (a x) q i k := sum_nonneg fun _ _ => pair_nn ..
  have sub : (∑ j, ∑ k, pair (a x) q (b,j) k) ≤ pairs (a x) q := by
    unfold pairs
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f:=fun c => ∑ j, ∑ k, pair (a x) q (c,j) k)
      (fun _ _ => sum_nonneg fun _ _ => row _) (mem_univ b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg _)) (nn x))
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have p : 0 ≤ μ x * ((Fintype.card A:ℝ) * ∑ k, pair (a x) q (b,j) k) :=
    mul_nonneg (nn _) (mul_nonneg (Nat.cast_nonneg _) (row _))
  by_cases legalx : result a q x = some b
  · rwa [ite_eq_left legalx,sub_self]
  rw [ite_eq_right legalx,sub_zero,weight]
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) (spoiled h legalx)) (nn _)
  · rwa [mul_zero]

variable [Fintype X]

lemma good (nn : ∀ x, 0 ≤ μ x) (mass : ∀ i, ∑ x, weight μ a q i x = 1)
    (small : 80 * charge μ a q ≤ Fintype.card (Bool × J)) (b : Bool) :
    39/40 * (Fintype.card J:ℝ) ≤ ∑ j, ∑ x, if result a q x = some b then weight μ a q (b,j) x else 0 := by
  have h := sum_le_sum (s:=univ) fun x _ => lost (a:=a) (q:=q) nn b x
  rw [sum_sub_distrib,sum_comm,sum_comm (f:=fun x j =>
    if result a q x = some b then weight μ a q (b,j) x else 0)] at h
  simp only [mass,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at small
  unfold charge at small
  linarith only [h,small]

/-- A word contributes to at most one successful row. This removes the
    multiplicity normalization when transferring the lower bound back. -/
lemma density (nn : ∀ x, 0 ≤ μ x) (mass : ∀ i, ∑ x, weight μ a q i x = 1)
    (small : 80 * charge μ a q ≤ Fintype.card (Bool × J)) (b : Bool) :
    39/40 * (Fintype.card J:ℝ) ≤
      (Fintype.card A:ℝ) * ∑ x, if result a q x = some b then μ x else 0 := by
  refine (good nn mass small b).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases e : result a q x = some b
  · have c : count (a x) q b = 1 := (count_legal (legal.mp e) b).trans (ite_eq_left rfl)
    unfold count at c
    simp only [ite_eq_left e,weight]
    rw [← mul_sum,← sum_filter,sum_const,c,one_smul]
    exact le_of_eq (mul_comm ..)
  · simp [e]

end PartialComposition.Quantum.Samples
