module

public import PachFloorLayer
public import PachCoordinates
public import PachIsotropy
public import PachCube

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Real Finset Matrix
open scoped RealInnerProductSpace Classical ENNReal

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The norm in the integrand is Euclidean; the domain has the product
sup norm, so its metric balls are the coordinate cubes of Proposition 2. -/
def floorDensity (B : E →ₗ[ℝ] E) (v : ι → ℝ) : ℝ :=
  (1 + ‖B (WithLp.toLp 2 v)‖^2)^(-((Fintype.card ι:ℝ)+2)/2)

variable (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hB : Function.Injective B)

theorem floorDensity_pos (v : ι → ℝ) : 0 < floorDensity B v := by
  unfold floorDensity
  positivity

theorem continuous_floorDensity : Continuous (floorDensity B) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous
  have b := B.continuous_of_finiteDimensional
  unfold floorDensity
  have c : Continuous (fun v => 1 + ‖B (WithLp.toLp 2 v)‖ ^ 2) := by fun_prop
  exact c.rpow_const (fun _ => Or.inl (by positivity))

include hB in
theorem integrable_floorDensity : Integrable (floorDensity B) := by
  have h := FloorLayer.integrable B hB
  rw [finrank_euclideanSpace] at h
  exact ((PiLp.volume_preserving_ofLp ι).integrable_comp_emb
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph.measurableEmbedding).mp h

include hB in
theorem integral_floorDensity : (∫ v, floorDensity B v) = ballKappa (Fintype.card ι) / |B.det| := by
  have h := FloorLayer.integral B hB
  rw [finrank_euclideanSpace] at h
  rw [← (PiLp.volume_preserving_ofLp ι).integral_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph.measurableEmbedding]
  exact h

def floorMeasure := volume.withDensity (fun v => ENNReal.ofReal (floorDensity B v))

include hB in
theorem floorMeasure_real {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (floorMeasure B).real S = ∫ v in S, floorDensity B v := by
  rw [floorMeasure,Measure.real,withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_floorDensity B hB).integrableOn
      (ae_of_all _ fun v => (floorDensity_pos B v).le),ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hS (fun v _ => (floorDensity_pos B v).le)

include hB in
theorem floorMeasure_total : (floorMeasure B).real Set.univ = ballKappa (Fintype.card ι) / |B.det| := by
  rw [floorMeasure_real B hB MeasurableSet.univ,setIntegral_univ,integral_floorDensity B hB]

include hB in
theorem floorMeasure_finite : IsFiniteMeasure (floorMeasure B) := by
  constructor
  unfold floorMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_floorDensity B hB)
      (ae_of_all _ fun v => (floorDensity_pos B v).le)]
  exact ENNReal.ofReal_lt_top

include hB in
theorem floorMeasure_neZero (hi : 0 < Fintype.card ι) : NeZero (floorMeasure B) := by
  have h : 0 < (floorMeasure B).real Set.univ := by
    rw [floorMeasure_total B hB]
    exact div_pos (ballKappa_pos hi) (FloorLayer.det_pos B hB)
  exact ⟨fun he => by simp [he,Measure.real] at h⟩

include hB in
/-- Strict two-sign bound in the sup metric, with the chart Jacobian already
accounted for. Empty bad sets and coincident rows need no special treatment. -/
theorem badCube_floorDensity_lt {α : ℝ} {J : Type*} {rows bad : Finset J}
    {sgn : J → Bool} {w : J → ι → ℝ} {r p : J → ℝ}
    (hi : 0 < Fintype.card ι) (hsub : bad ⊆ rows) (hp : ∀ i ∈ rows, 0 ≤ p i) (hα : 0 < α)
    (hbad : ∀ i ∈ bad, (∑ j ∈ rows with sgn j = sgn i ∧ dist (w j) (w i) < 2 * r i,
      p j) < α) :
    (∑ i ∈ bad, p i * ∫ v in Metric.ball (w i) (r i), floorDensity B v) <
      2 * α * (ballKappa (Fintype.card ι) / |B.det|) := by
  let : IsFiniteMeasure (floorMeasure B) := floorMeasure_finite B hB
  let : NeZero (floorMeasure B) := floorMeasure_neZero B hB hi
  have h := badCube_weighted_measure_lt (floorMeasure B) hsub hp hα hbad
  rw [← Finset.sum_filter_add_sum_filter_not bad (fun i => sgn i = true),two_mul,add_mul]
  simpa only [Bool.not_eq_true,floorMeasure_real B hB measurableSet_ball,
    floorMeasure_total B hB] using add_lt_add (h true) (h false)

#check badCube_floorDensity_lt
#print axioms badCube_floorDensity_lt

namespace RowCoordinates
variable {r : ι → EuclideanSpace ℝ (Option ι)} (C : RowCoordinates r)

/-- Hadamard on the augmented unit-row chart, including its unit normal. -/
theorem det_bounds (hr : ∀ i, ‖r i‖ = 1) : 0 < |C.B.det| ∧ |C.B.det| ≤ 1 := by
  classical
  have hp := FloorLayer.det_pos C.B C.inj
  refine ⟨hp,?_⟩
  let A := D r C.normal
  have ha : A.det ≠ 0 := abs_pos.mp (C.abs_det_normal.symm ▸ hp)
  have ht : (A * Aᵀ).trace = Fintype.card (Option ι) := by
    have e (i : Option ι) : (A * Aᵀ) i i = 1 := by
      let x := Option.elim i C.normal r
      have hx : ‖x‖ = 1 := by cases i with
        | none => exact C.norm_normal
        | some j => exact hr j
      change x.ofLp ⬝ᵥ x.ofLp = 1
      rw [← show ⟪x,x⟫ = x.ofLp ⬝ᵥ x.ofLp by rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial],
        real_inner_self_eq_norm_sq,hx,one_pow]
    simp [Matrix.trace,Matrix.diag_apply,e]
  have hd : (A * Aᵀ).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · change (A * Aᵀ)ᴴ = A * Aᵀ
      simp
    intro v hv
    have hi : Aᵀ *ᵥ v ≠ 0 := fun h => hv (mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [det_transpose])))
      (h.trans (mulVec_zero _).symm))
    rw [star_trivial,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  have h := (det_le_one_of_trace_eq_card hd ht).1
  unfold A at h
  rw [det_mul,det_transpose,← sq,← sq_abs,C.abs_det_normal] at h
  nlinarith

end RowCoordinates

#check integral_floorDensity
#check integrable_floorDensity
#check floorMeasure_real
#check floorMeasure_total
#check RowCoordinates.det_bounds
#print axioms integral_floorDensity
#print axioms integrable_floorDensity
#print axioms floorMeasure_total
#print axioms RowCoordinates.det_bounds

end PachSelection
