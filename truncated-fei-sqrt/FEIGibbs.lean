module

public import FEI

/-! Product-reference entropy bounds in nats, including the truncation in Theorem 2. -/

@[expose] public section
namespace FEI
open Finset Real

variable {n : ℕ} {p : Spectrum n}

private theorem marginal_bounds (hp : Law p) (i : Fin n) :
    0 ≤ marginal p i ∧ marginal p i ≤ 1 := by
  constructor
  · exact sum_nonneg fun S _ => ite_nonneg (hp.1 S) le_rfl
  · unfold marginal
    refine le_trans (sum_le_sum ?_) hp.2.le
    intro S _
    split
    · exact le_rfl
    · exact hp.1 S

private theorem positive_on_atom (hp : Law p) {S : Finset (Fin n)} (hs : 0 < p S)
    (i : Fin n) (hi : i ∈ S) : 0 < marginal p i := by
  unfold marginal
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun T : Finset (Fin n) =>
    if i ∈ T then p T else 0) (fun T _ => ite_nonneg (hp.1 T) le_rfl) (mem_univ S))
  rwa [ite_eq_left hi]

private theorem reference_mass (hp : Law p) :
    (∑ S : Finset (Fin n), (∏ i ∈ S, marginal p i) / exp (influence p)) ≤ 1 := by
  rw [← sum_div, div_le_iff₀ (exp_pos _), one_mul, influence, Real.exp_sum]
  have h := Finset.prod_add_one (f := marginal p) univ
  rw [powerset_univ] at h
  rw [← h]
  exact prod_le_prod₀ (fun i _ => add_nonneg (marginal_bounds hp i).1 zero_le_one)
    (fun i _ => Real.add_one_le_exp _)

/-- Apply the exponential tangent to the product reference divided by `exp I`.
On atoms where the cost already pays `info + 1`, the tangent's left side is
nonpositive. This charges the truncation penalty directly, before summing. -/
private theorem product_gibbs (hp : Law p) (cost : Spectrum n)
    (hcost : ∀ S, 0 < p S → weight p S ≤ cost S ∨ info (p S) + 1 ≤ cost S) :
    entropy p ≤ (∑ S, p S * cost S) + influence p := by
  have hi : 0 ≤ influence p := sum_nonneg fun i _ => (marginal_bounds hp i).1
  have hpoint (S : Finset (Fin n)) :
      p S * info (p S) - p S * cost S + p S * (1 - influence p) ≤
        (∏ i ∈ S, marginal p i) / exp (influence p) := by
    have hq : 0 ≤ (∏ i ∈ S, marginal p i) / exp (influence p) :=
      div_nonneg (prod_nonneg fun i _ => (marginal_bounds hp i).1) (exp_pos _).le
    rcases (hp.1 S).eq_or_lt with hz | hs
    · simpa only [← hz, zero_mul, sub_zero, add_zero] using hq
    rcases hcost S hs with hw | hc
    · have he : exp (-weight p S) = ∏ i ∈ S, marginal p i := by
        rw [weight, ← sum_neg_distrib, Real.exp_sum]
        exact prod_congr rfl fun i h => by
          rw [info, neg_neg, Real.exp_log (positive_on_atom hp hs i h)]
      calc
        _ ≤ p S * ((info (p S) + -weight p S - influence p) + 1) := by
          linarith only [mul_le_mul_of_nonneg_left hw hs.le]
        _ ≤ p S * exp (info (p S) + -weight p S - influence p) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hs.le
        _ = _ := by
          rw [Real.exp_sub, Real.exp_add, he, info, Real.exp_neg, Real.exp_log hs,
            ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · refine le_trans ?_ hq
      linarith only [mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right hi)) hs.le]
  have h := (sum_le_sum (s := univ) (fun S _ => hpoint S)).trans (reference_mass hp)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp.2] at h
  unfold entropy
  linarith only [h]

/-- Entropy in nats bounded by the coordinate marginal costs, including zero marginals. -/
theorem entropy_marginal (hp : Law p) :
    entropy p ≤ ∑ i, marginal p i * (1 + info (marginal p i)) := by
  refine (product_gibbs hp (weight p) (fun _ _ => Or.inl le_rfl)).trans_eq ?_
  simp only [mul_add, mul_one, sum_add_distrib]
  rw [add_comm, influence]
  congr 1
  simp only [marginal, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_mem_eq, weight, mul_sum]
  rfl

/-- Theorem 2, Step 4: capped Gibbs bound with the truncation penalty absorbed in `budget`. -/
theorem gibbs_budget {M : ℝ} (hp : Law p) (hm : 0 < M) (hc : capped p M) :
    entropy p ≤ (1 + 1 / M) * budget p M + influence p := by
  let cost : Spectrum n := fun S => (1 + 1 / M) * min M (weight p S)
  have hcost (S : Finset (Fin n)) (hs : 0 < p S) :
      weight p S ≤ cost S ∨ info (p S) + 1 ≤ cost S := by
    unfold cost
    rcases le_total M (weight p S) with hw | hw
    · right
      rw [min_eq_left hw, add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
      exact add_le_add_left (hc S hs) _
    · left
      have hn : 0 ≤ weight p S := by
        apply sum_nonneg
        intro i _
        exact neg_nonneg.mpr (Real.log_nonpos (marginal_bounds hp i).1 (marginal_bounds hp i).2)
      rw [min_eq_right hw, add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hn)
  refine (product_gibbs hp cost hcost).trans_eq ?_
  rw [budget, mul_sum]
  exact congrArg (· + influence p) (sum_congr rfl fun S _ => mul_left_comm _ _ _)

#print axioms entropy_marginal
#print axioms gibbs_budget

end FEI
