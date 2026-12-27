module

public import MoveProductTail
public import MoveMonomial
public import MoveEdges

@[expose] public section
noncomputable section
namespace Move
open JumpCharge MeasureTheory Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {p ε K : ℝ} {d k : ℕ} {P : Config X → E} {W : Config X → F}
  {m : Config X → Finset I → ℝ} (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Both observables are integrable without any moment condition on `P`. -/
theorem product_integrable (hm : OutsideLaw m p) (hp : StronglyMeasurable P)
    (hw : Integrable (fun x => ‖W x‖^2) (Measure.pi μ)) (ε : ℝ) :
    Integrable (fun b => ‖W b.1‖^2 * (∑ H, m b.1 H * cost ε (P b.1) (P (replace b.1 b.2 H))))
      ((Measure.pi μ).prod (Measure.pi μ)) ∧
    Integrable (fun b => ‖W b.1‖^2 * (∑ H, m b.1 H * relativeMove ε (P b.1) (P (replace b.1 b.2 H))))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  have he (H : Finset I) : Measurable (fun b : Config X × Config X => replace b.1 b.2 H) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ H
    · simp only [replace,ite_eq_left hi]; exact (measurable_pi_apply i).comp measurable_snd
    · simp only [replace,ite_eq_right hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hw' := (measurePreserving_fst (ν := Measure.pi μ)).integrable_comp_of_integrable hw
  have ht (f : E → E → ℝ) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1)
      (hmeas : ∀ H, Measurable (fun b : Config X × Config X => f (P b.1) (P (replace b.1 b.2 H)))) :
      Integrable (fun b => ‖W b.1‖^2 * (∑ H, m b.1 H * f (P b.1) (P (replace b.1 b.2 H))))
        ((Measure.pi μ).prod (Measure.pi μ)) := by
    refine hw'.mono' (hw'.aestronglyMeasurable.mul (Finset.measurable_sum univ
      (fun H _ => ((hm.measurable H).comp measurable_fst).mul (hmeas H))).aestronglyMeasurable) ?_
    apply Filter.Eventually.of_forall
    intro b
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun H _ =>
      mul_nonneg (hm.nonneg _ H) (hf _ _).1))]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sum_le_sum fun H _ =>
      mul_le_of_le_one_right (hm.nonneg _ H) (hf _ _).2).trans_eq (hm.total _))
  have h₁ : StronglyMeasurable (fun b : Config X × Config X => P b.1) := hp.comp_measurable measurable_fst
  constructor
  · refine ht (cost ε) (fun a b => ⟨cost_nonneg _ _ _,min_le_left ..⟩) ?_
    intro H
    have h₂ := hp.comp_measurable (he H)
    exact measurable_const.min ((((h₁.sub h₂).norm.measurable.pow_const 2).div
      ((h₁.norm.measurable.pow_const 2).add (h₂.norm.measurable.pow_const 2))).div_const _)
  · refine ht (relativeMove ε) (by intro a b; unfold relativeMove; split <;> norm_num) ?_
    intro H
    have h₂ := hp.comp_measurable (he H)
    have hv := (h₁.norm.measurable.max h₂.norm.measurable).const_mul ε
    exact Measurable.ite ((measurableSet_lt measurable_const hv).inter
      (measurableSet_le hv (h₁.sub h₂).norm.measurable)) measurable_const measurable_const

theorem product_tail_integrable (hp : StronglyMeasurable P)
    (hw : Integrable (fun x => ‖W x‖^2) (Measure.pi μ)) (K : ℝ) :
    Integrable (fun x => ‖W x‖^2 * (if K ≤ productLocal μ P x then (1 : ℝ) else 0)) (Measure.pi μ) := by
  have hm : Measurable (productLocal μ P) := Finset.measurable_sum _ fun i _ =>
    ((branch_meas hp i).stronglyMeasurable.integral_prod_right' (ν := μ i)).measurable
  refine hw.mono' (hw.aestronglyMeasurable.mul (Measurable.ite (measurableSet_le measurable_const hm)
    measurable_const measurable_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  split <;> simp

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

theorem real_product (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {Q : (I → ℝ) → E} {V : (I → ℝ) → F} {M : (I → ℝ) → Finset I → ℝ}
    (hq : TotalDegree d Q) (hd : 1 ≤ d) (hv : TotalDegree k V)
    (hi : Integrable (fun x => ‖V x‖^2) (Measure.pi ν)) (hz : 0 < ∫ x, ‖V x‖^2 ∂Measure.pi ν)
    (hm : OutsideLaw M p) (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 < K) :
    productProb ν V Q M (cost ε) ≤ 192*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    productProb ν V Q M (relativeMove ε) ≤ 384*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    (∫ x, ‖V x‖^2 * (if K ≤ productLocal ν Q x then 1 else 0) ∂Measure.pi ν) /
      (∫ x, ‖V x‖^2 ∂Measure.pi ν) ≤ 18*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)/K) := by
  obtain ⟨hc,hmv⟩ := product_resampling ν hq.local hd hv.local hi hz hm h hε hε'
  exact ⟨hc,hmv,product_tail ν hq.local hd hq.stronglyMeasurable hv.local hi hz hK⟩

end Move
#check Move.real_product
#check Move.product_tail
#check Move.Pair.relative_cost
#check Move.Mask.movement
#print axioms Move.product_integrable
#print axioms Move.product_tail_integrable
#print axioms Move.real_product
#print axioms Move.product_tail
#print axioms Move.relative_tail
#print axioms Move.threshold_tail
#print axioms Move.local_cost
#print axioms Move.threshold_surface
#print axioms Move.threshold_mean
#print axioms Move.Pair.relative_cost
#print axioms Move.Pair.relative_move
#print axioms Move.Mask.movement
#print axioms Move.relative_movement
#print axioms Move.resampling
#print axioms Move.relative_modal
#print axioms Move.iid_fraction
#print axioms Move.iid_modal
