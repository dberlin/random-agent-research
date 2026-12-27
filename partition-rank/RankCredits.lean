module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Anchor
open Finset Real

/-- Credit of guessing a symbol with conditional probability `p`. -/
def credit (p : ℝ) := max 0 (2 * log 2 + log p)

variable {X : Type*}

/-- Only three symbols can have positive credit, and their total credit
is at most two bits. The estimate works with subprobabilities. -/
theorem credits (s : Finset X) (p : X → ℝ) (pos : ∀ x ∈ s, 0 < p x)
    (sub : ∑ x ∈ s, p x ≤ 1) : ∑ x ∈ s, credit (p x) ≤ 2 * log 2 := by
  classical
  let t := s.filter fun x => 0 < 2 * log 2 + log (p x)
  have incl : t ⊆ s := filter_subset _ _
  have sum : ∑ x ∈ t, p x ≤ 1 := (sum_le_sum_of_subset_of_nonneg incl
    (fun x hx _ => (pos x hx).le)).trans sub
  have high (x) (hx : x ∈ t) : 1/4 < p x := by
    have hh := (mem_filter.mp hx).2
    have l4 : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
    apply (log_lt_log_iff (by norm_num) (pos x (incl hx))).mp
    rw [log_div (by norm_num) (by norm_num),log_one,l4]; linarith
  rw [← sum_subset incl (f := fun x => credit (p x)) (by
    intro x hx h
    have le : 2 * log 2 + log (p x) ≤ 0 := le_of_not_gt fun e => h (mem_filter.mpr ⟨hx,e⟩)
    exact max_eq_left le)]
  rcases t.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have card : t.card < 4 := by
    have lt := (sum_lt_sum_of_nonempty h high).trans_le sum
    rw [sum_const,nsmul_eq_mul] at lt
    exact_mod_cast (show (t.card:ℝ) < 4 by linarith)
  have low : 0 < t.card := card_pos.mpr h
  have npos : 0 < (t.card:ℝ) := by positivity
  have aux (x) (hx : x ∈ t) : credit (p x) ≤
      (2 * log 2 - log t.card - 1) + (t.card:ℝ) * p x := by
    rw [credit,max_eq_right (mem_filter.mp hx).2.le]
    have pp := pos x (incl hx)
    have e := log_le_sub_one_of_pos (mul_pos npos pp)
    rw [log_mul npos.ne' pp.ne'] at e
    linarith
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have b := mul_le_mul_of_nonneg_left sum npos.le
  have bound : (t.card:ℝ) * (2 * log 2 - log t.card) ≤ 2 * log 2 := by
    have l3 : 4 * log 2 ≤ 3 * log 3 := by
      have lt := log_le_log (by norm_num : 0 < (2:ℝ)^4) (by norm_num : (2:ℝ)^4 ≤ 3^3)
      rw [log_pow,log_pow] at lt; norm_num at lt; exact lt
    interval_cases t.card <;> norm_num <;> linarith
  linarith

/-- Prefix predictions can be used in every refinement where one site
is missing. The most massive atom under *any* nonnegative weights does
at least as well as those predictions. -/
theorem modal (s : Finset X) (p w : X → ℝ) (a : X) (ha : a ∈ s)
    (pos : ∀ x ∈ s, 0 < p x) (sub : ∑ x ∈ s, p x ≤ 1)
    (nn : ∀ x ∈ s, 0 ≤ w x) (mode : ∀ x ∈ s, w x ≤ w a) :
    2 * log 2 * (∑ x ∈ s, w x - w a) ≤ ∑ x ∈ s, w x * (-log (p x)) := by
  have le : ∑ x ∈ s, w x * (2 * log 2 + log (p x)) ≤ w a * (2 * log 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (credits s p pos sub) (nn a ha))
    rw [mul_sum]
    apply sum_le_sum; intro x hx
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (nn x hx)).trans
      (mul_le_mul_of_nonneg_right (mode x hx) (le_max_left _ _))
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_neg,sum_neg_distrib] at le ⊢
  linarith

end Anchor
end
