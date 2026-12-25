module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Secret
open scoped Classical
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω] {η : I → ℝ} {r : ℕ}

/-- Truncate a product of signed rows, bounding the integrand only on their joint support. -/
theorem signed_tail (φ ν : I → Ω → ℝ) (p : (I → Ω) → ℝ) (pos : ∀ i, 0 ≤ η i)
    (hφ : ∀ i, (∑ y, |φ i y|) ≤ 1+η i) (hν : ∀ i, (∑ y, |ν i y|) ≤ η i)
    (bound : ∀ x, (∀ i, φ i (x i) ≠ 0 ∨ ν i (x i) ≠ 0) → |p x| ≤ 4/3)
    (charge : (∏ i, (1+17*η i)) ≤ (2:ℝ)^(r+1)) :
    |(∑ S ∈ (univ : Finset I).powerset.filter (fun S => S.card ≤ r), mean (chooseRows φ ν S) p) -
      mean (fun i y => φ i y + ν i y) p| ≤ 1/6 := by
  have full : mean (fun i y => φ i y + ν i y) p =
      ∑ S ∈ (univ : Finset I).powerset, mean (chooseRows φ ν S) p := by
    have e := expansion φ ν p
    rw [sum_erase_eq_sub (by simp), show chooseRows φ ν ∅ = φ by ext; simp [chooseRows]] at e
    linarith only [e]
  have term (S : Finset I) : |mean (chooseRows φ ν S) p| ≤
      4/3 * ((∏ i ∈ S, η i) * ∏ i ∈ univ \ S, (1+η i)) := by
    let W := chooseRows φ ν S
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ x : I → Ω, 4/3 * ∏ i, |W i (x i)| := by
        apply sum_le_sum; intro x _; rw [abs_mul, ← abs_prod]
        by_cases q : ∏ i, W i (x i) = 0
        · change _ * |∏ i, W i (x i)| ≤ _; rw [q, abs_zero, mul_zero, mul_zero]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply bound; intro i
        have hi := prod_ne_zero_iff.mp q i (mem_univ _)
        by_cases h : i ∈ S
        · right; simpa only [W, chooseRows, ite_eq_left h] using hi
        · left; simpa only [W, chooseRows, ite_eq_right h] using hi
      _ ≤ 4/3 * ∏ i, (if i ∈ S then η i else 1+η i) := by
        rw [← mul_sum, ← Fintype.prod_sum (fun i y => |W i y|)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply prod_le_prod₀ (fun _ _ => by positivity); intro i _
        by_cases h : i ∈ S
        · simpa only [W, chooseRows, ite_eq_left h] using hν i
        · simpa only [W, chooseRows, ite_eq_right h] using hφ i
      _ = _ := by rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]
  rw [full, sum_filter, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 16^(r+1) by positivity), mul_sum]
  calc
    _ ≤ ∑ S ∈ (univ : Finset I).powerset, 4/3 * ((∏ i ∈ S, 16*η i) * ∏ i ∈ univ \ S, (1+η i)) := by
      apply sum_le_sum; intro S _
      by_cases h : S.card ≤ r
      · rw [ite_eq_left h, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg
          (prod_nonneg fun i _ => mul_nonneg (by norm_num) (pos i))
          (prod_nonneg fun i _ => add_nonneg zero_le_one (pos i)))
      rw [ite_eq_right h, zero_sub, abs_neg]
      calc
        _ ≤ 16^S.card * (4/3 * ((∏ i ∈ S, η i) * ∏ i ∈ univ \ S, (1+η i))) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.lt_of_not_ge h)) (term S)
            (abs_nonneg _) (by positivity)
        _ = _ := by rw [prod_mul_distrib, prod_const]; ring
    _ = 4/3 * ∏ i, (1+17*η i) := by
      rw [← mul_sum, ← prod_add (fun i => 16*η i) (fun i => 1+η i)]
      congr 1
      exact prod_congr rfl fun i _ => by ring
    _ ≤ 4/3 * (2:ℝ)^(r+1) := mul_le_mul_of_nonneg_left charge (by norm_num)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 16) r]

#check signed_tail
#print axioms signed_tail
end
end PartialComposition.Unbounded
