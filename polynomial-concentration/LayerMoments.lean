module

public import LayerUpper

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I E G J : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : Cube I → E} {V : Cube I → G}
  {d k : ℕ} {h p : ℝ}

/-- The exact product estimate also holds at witness degree zero. -/
theorem tensor_moment (hv : Poly univ k V) (hf : Poly univ d F) :
    (𝔼 x, ‖V x‖^2 * ‖F x‖^2) ≤ Real.exp 2 * (2*(k:ℝ)+3)^d * rmsSq V * rmsSq F := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have he : (1+2/((k:ℝ)+1))^k ≤ Real.exp 2 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+2/((k:ℝ)+1) ≤ Real.exp (2/(k+1)) by
      linarith [Real.add_one_le_exp (2/((k:ℝ)+1))]) k).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]; linarith
  have H := mixed hv hf (by positivity : 0 < 2/((k:ℝ)+1)) (by positivity : 0 < 2*((k:ℝ)+1))
    (by field_simp; ring)
  rw [show 1+2*((k:ℝ)+1)=2*k+3 by ring] at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity)) (rmsSq_nonneg _)) (rmsSq_nonneg _))

variable [Fintype J] {μ : J → ℝ} {U : J → Finset I}

omit [Fintype I] in
private theorem hit_marginal (hμ : ∀ j, 0 ≤ μ j) (ht : ∑ j, μ j = 1) (hp : 0 ≤ p)
    (hm : ∀ i, (∑ j with i ∈ U j, μ j) ≤ p) (S : Finset I) :
    (∑ j with ¬Disjoint S (U j), μ j) ≤ Real.sqrt p * Real.sqrt S.card := by
  let T := univ.filter fun j => ¬Disjoint S (U j)
  have h₁ : ∑ j ∈ T, μ j ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun j _ _ => hμ j)).trans_eq ht
  have h₂ : ∑ j ∈ T, μ j ≤ p * S.card := by
    have h := sum_le_sum (s := S) fun i _ => hm i
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    refine le_trans ?_ h
    simp only [T,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    have nn (i) (_ : i ∈ S) : 0 ≤ if i ∈ U j then μ j else 0 := by split; exact hμ j; exact le_rfl
    split
    · rename_i he
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp he
      simpa only [ite_eq_left hj] using single_le_sum nn hi
    exact sum_nonneg nn
  rw [← Real.sqrt_mul hp,Real.le_sqrt (sum_nonneg fun _ _ => hμ _) (by positivity),sq]
  exact (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => hμ _) zero_le_one).trans_eq (one_mul _)

omit [Fintype J] in
private theorem fractional_ball (hf : Poly univ d F) (hh : 0 < h) :
    (∑ S, Real.sqrt S.card * ‖coeff (testBall F h) S‖^2) ≤ Real.sqrt 3 * d := by
  let q (x : Cube I) := h^2 + ‖F x‖^2
  have hp (x) : 0 < q x := by unfold q; positivity
  have hq : RationalWalsh.Degree (d+d) q := by
    simp only [q, ← real_inner_self_eq_norm_sq]
    exact .add (.const _ _) (polyInner hf hf)
  have hg : RationalWalsh.Degree (d+d) (fun x => q x • testBall F h x) := by
    have he (x) : q x • testBall F h x = h^2 + (-(1/2:ℝ)) • q x := by
      change q x * (h^2/q x - 1/2) = h^2 + (-(1/2:ℝ))*q x
      rw [mul_sub, mul_div_cancel₀ _ (hp x).ne']; ring
    simp only [he]; exact .add (.const _ _) (hq.scale _)
  have hb (x) : ‖testBall F h x‖^2 ≤ 1/4 := by
    have hu : h^2 / q x ≤ 1 := (div_le_one (hp x)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hl : 0 ≤ h^2 / q x := div_nonneg (sq_nonneg _) (hp x).le
    rw [Real.norm_eq_abs,sq_abs]
    change (h^2 / q x - 1/2)^2 ≤ 1/4
    nlinarith
  refine (RationalWalsh.fair_positive hq hp hg hb).trans_eq ?_
  push_cast; ring

theorem noise (hf : Poly univ d F) (hh : 0 < h) (hμ : ∀ j, 0 ≤ μ j) (ht : ∑ j, μ j = 1)
    (hp : 0 ≤ p) (hm : ∀ i, (∑ j with i ∈ U j, μ j) ≤ p) :
    (∑ j, μ j * (𝔼 x, variance (testBall F h) (U j) x)) ≤ Real.sqrt 3 * d * Real.sqrt p := by
  simp only [varianceAvg,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fractional_ball hf hh) (Real.sqrt_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [← sum_filter,← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hit_marginal hμ ht hp hm S) (sq_nonneg _)

/-- Arbitrary joint law on masks, and any nonnegative outside density. -/
theorem noise_weighted (hf : Poly univ d F) (hh : 0 < h) (hμ : ∀ j, 0 ≤ μ j) (ht : ∑ j, μ j = 1)
    (hp : 0 ≤ p) (hm : ∀ i, (∑ j with i ∈ U j, μ j) ≤ p) {H : Finset I}
    (hu : ∀ j, U j ⊆ H) {Z : Cube I → ℝ} (hz : ∀ x, 0 ≤ Z x)
    (ho : ∀ x z, Z (overwrite x H z) = Z x) :
    (∑ j, μ j * (𝔼 x, Z x * variance (testBall F h) (U j) x)) ≤
      Real.sqrt 3 * d * Real.sqrt p * (𝔼 x, Z x) := by
  simp only [mul_expect,← expect_sum_comm]
  rw [← resample H]
  apply expect_le_expect
  intro x _
  have he (i) (z y : Cube I) : overwrite (overwrite x H z) (U i) y = overwrite x H (overwrite z (U i) y) := by
    funext a
    by_cases ha : a ∈ U i
    · simp [overwrite,ha,hu i ha]
    simp [overwrite,ha]
  let f (z) := F (overwrite x H z)
  have hg (i z) : variance (testBall F h) (U i) (overwrite x H z) = variance (testBall f h) (U i) z := by
    simp only [variance,conditional,testBall,he,f]
  simp only [ho,hg,expect_sum_comm,← mul_expect,mul_left_comm _ (Z x),← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (noise (hf.overwrite x H) hh hμ ht hp hm) (hz _)

end Layer
#print axioms Layer.tensor_moment
#print axioms Layer.noise_weighted
