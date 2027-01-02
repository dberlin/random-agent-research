module

public import SignedLaw
public import SignedConditional

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedConditional
open Module MeasureTheory ProbabilityTheory Real SignedScore
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (B : Basis (Fin n) ℝ E) (t α : ℝ)

/-- Directional pair differences are bounded on the whole sphere, also
when the basis is poorly conditioned. There is no uniformity in `B` here. -/
theorem pair_integrable (hm : 0 < (stdGaussian E).real (basisInterior B))
    (i : Fin n × Fin n) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => f (diff (Y B t α) i w)) (law B) := by
  let g := fun x : E => f (SignedLoss.scale n t * √(n:ℝ) *
    (⟪B i.1,x⟫-⟪B i.2,x⟫-(1-α)*(B.equivFun x i.1-B.equivFun x i.2)))
  have hg : Continuous g := by
    have hb : Continuous B.equivFun := B.equivFun.toLinearMap.continuous_of_finiteDimensional
    unfold g
    exact hf.comp (continuous_const.mul (((continuous_const.inner continuous_id').sub
      (continuous_const.inner continuous_id')).sub (continuous_const.mul
        (((continuous_apply i.1).comp hb).sub ((continuous_apply i.2).comp hb)))))
  let u := fun x : E => ‖x‖⁻¹ • x
  have hu : Measurable u := (measurable_id.norm.inv).smul measurable_id
  have he : (fun w => f (diff (Y B t α) i w)) = g ∘ u := by
    funext x
    simp only [Function.comp_apply,g,u,diff,Y_sub,real_inner_smul_right,map_smul,
      Pi.smul_apply,smul_eq_mul]
    congr 1
    ring
  have hμ : stdGaussian E (basisInterior B) ≠ 0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hm
    exact lt_irrefl _ hm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hg.continuousOn
  rw [he]
  refine Integrable.smul_measure ((integrable_const C).mono'
    (hg.measurable.comp hu).aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      hC (u x) ?_)) (ENNReal.inv_ne_top.mpr hμ)
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hx : x = 0
  · simp [hx,u]
  exact (NormedSpace.norm_normalize hx).le

def pairLoss (ν : ℝ) (i : Fin n × Fin n) :=
  ∫ x, SignedScore.loss ν (diff (Y B t α) i x) ∂law B

def deviation (i : Fin n × Fin n) :=
  √(∫ x, diff (Y B t α) i x ^ 2 ∂law B)

def Third : Prop := ∀ i, (∫ x, |diff (Y B t α) i x|^3 ∂law B) ≤ 2.67 * deviation B t α i ^ 3

theorem pairLaw {ν : ℝ} (hν : 0 ≤ ν) (hm : 0 < (stdGaussian E).real (basisInterior B))
    (h : Third B t α) :
    PairLaw (law B) (Y B t α) ν (pairLoss B t α ν) (deviation B t α) := by
  refine ⟨fun i => pair_integrable B t α hm i (f := SignedScore.loss ν) ?_, fun _ => rfl,
    fun i => pair_integrable B t α hm i (f := fun x => x^2) (by fun_prop),
    fun i => pair_integrable B t α hm i (f := fun x => |x|^3) (by fun_prop),
    fun _ => sqrt_nonneg _, fun i => (sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm, h⟩
  unfold SignedScore.loss
  exact (continuous_id'.pow 2).div (continuous_const.add (continuous_const.mul continuous_id'.abs))
    (fun x => (show 0 < 2+ν*|x| by positivity).ne')

end SphericalCovering.SignedConditional
