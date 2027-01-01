module

public import PromiseSuffixTransfer
public import Mathlib.Analysis.Analytic.Order

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset ProductLaw
open scoped Classical
variable {ι : Type} {a : ℂ} {k : ℕ}

/-- A single vanishing condition on every character seen by the law.
For a suffix use A = {i : bin i ≥ s}. -/
def Requires [Fintype ι] (φ : Cube ι → ℝ) (A : Finset ι) (k : ℕ) :=
  ∀ S : Finset ι, (∑ z, φ z*walsh S z) ≠ 0 → k ≤ (S ∩ A).card

lemma order_sum (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, k ≤ analyticOrderAt (f i) a) :
    k ≤ analyticOrderAt (fun w => ∑ i ∈ s, f i w) a := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact le_top.trans_eq analyticOrderAt_zero.symm
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (le_min (h _ (mem_insert_self ..)) (ih fun j hj => h _ (mem_insert_of_mem hj))).trans
      le_analyticOrderAt_add

lemma order_prod (s A : Finset ι) (f : ι → ℂ → ℂ)
    (an : ∀ i, AnalyticAt ℂ (f i) a) (kill : ∀ i ∈ A, f i a = 0) :
    ((s ∩ A).card : ℕ∞) ≤ analyticOrderAt (fun w => ∏ i ∈ s, f i w) a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    rw [analyticOrderAt_fun_mul (an i) (show AnalyticAt ℂ (fun w => ∏ j ∈ s, f j w) a by fun_prop)]
    by_cases e : i ∈ A
    · have one : 1 ≤ analyticOrderAt (f i) a :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ((an i).analyticOrderAt_ne_zero.mpr (kill i e)))
      rw [insert_inter_of_mem e,card_insert_of_notMem (by simp [hi]),Nat.cast_add,Nat.cast_one,add_comm]
      exact add_le_add one ih
    rw [insert_inter_of_notMem e]
    exact ih.trans (le_add_self)

variable [Fintype ι]

def signedProduct (φ : Cube ι → ℝ) (u : ι → Bool → ℂ) :=
  ∑ z : Cube ι, (φ z : ℂ) * ∏ i, u i (z i)

def difference (u : Bool → ℂ) := (u true-u false)/2
def center (u : Bool → ℂ) := (u true+u false)/2

lemma split_product (φ : Cube ι → ℝ) (u : ι → Bool → ℂ) : signedProduct φ u =
    ∑ S : Finset ι, ((∑ z, φ z * walsh S z : ℝ) : ℂ) *
      (∏ i ∈ S, difference (u i)) * ∏ i ∈ Sᶜ, center (u i) := by
  have expand (z : Cube ι) : ∏ i, u i (z i) =
      ∑ S : Finset ι, ((walsh S z : ℝ) : ℂ) * (∏ i ∈ S, difference (u i)) *
        ∏ i ∈ Sᶜ, center (u i) := by
    have idn (i : ι) : u i (z i) = (bit i z : ℂ) * difference (u i) + center (u i) := by
      unfold difference center bit
      cases z i <;> norm_num [sgn] <;> ring
    simp only [idn,Fintype.prod_add,prod_mul_distrib,walsh,Complex.ofReal_prod]
  simp only [signedProduct,expand,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro z _
  ring

lemma signed_order {φ : Cube ι → ℝ} {A : Finset ι} (req : Requires φ A k)
    (u : ι → Bool → ℂ → ℂ) (an : ∀ i b, AnalyticAt ℂ (u i b) a)
    (flat : ∀ i ∈ A, u i true a = u i false a) :
    k ≤ analyticOrderAt (fun w => signedProduct φ (fun i b => u i b w)) a := by
  simp only [split_product]
  apply order_sum
  intro S _
  by_cases zero : ∑ z, φ z*walsh S z = 0
  · simp only [zero,Complex.ofReal_zero,zero_mul]
    exact le_top.trans_eq analyticOrderAt_zero.symm
  let F := fun i w => difference (fun b => u i b w)
  have af : ∀ i, AnalyticAt ℂ (F i) a := by intro i; unfold F difference; fun_prop
  have lower := order_prod (a:=a) S A F af (fun i hi => by simp [F,difference,flat i hi])
  have occ : (k:ℕ∞) ≤ (↑(S ∩ A).card : ℕ∞) := by exact_mod_cast req S zero
  let e := ((∑ z, φ z * walsh S z : ℝ) : ℂ)
  have ac : AnalyticAt ℂ (fun w => ∏ i ∈ Sᶜ, center (fun b => u i b w)) a := by
    unfold center; fun_prop
  have ap : AnalyticAt ℂ (fun w => ∏ i ∈ S, F i w) a := by fun_prop
  change (k:ℕ∞) ≤ analyticOrderAt (fun w => e * (∏ i ∈ S, F i w) *
    ∏ i ∈ Sᶜ, center (fun b => u i b w)) a
  have ae : AnalyticAt ℂ (fun _ => e) a := analyticAt_const
  have ep : AnalyticAt ℂ (fun w => e * ∏ i ∈ S, F i w) a := ae.mul ap
  rw [analyticOrderAt_fun_mul ep ac,analyticOrderAt_fun_mul ae ap]
  exact ((occ.trans lower).trans le_add_self).trans le_self_add

end PartialComposition.Suffix
