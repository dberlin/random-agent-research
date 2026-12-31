module

public import PachGaussianIntegral
public import PachGaussianRows
public import PachFacetGlobal

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Matrix MeasureTheory ProbabilityTheory WithLp
variable {ι κ : Type} [DecidableEq ι] [Fintype κ] {I : Finset ι} {A : ArrayOn ι}

/-- Standard Gaussian projection onto a spanning family of rows. The rows
need not be an orthonormal family; the identity uses their actual Gram. -/
theorem projection_probability (hp : Positive I A) {U : Matrix (↥I) κ ℝ}
    (hu : U * Uᵀ = block I A) :
    (∫ x, positiveMask (U *ᵥ x.ofLp) ∂stdGaussian (EuclideanSpace ℝ κ)) = probability I A := by
  obtain ⟨B,hb,he⟩ := block_factor hp
  let f (y : EuclideanSpace ℝ (↥I)) := positiveMask y.ofLp
  have hf : Measurable f := (positiveMask_measurable _).comp
    (PiLp.continuous_ofLp 2 (fun _ : ↥I => ℝ)).measurable
  have heq := map_eq_of_rowGram (hu.trans he.symm)
  have hproj : Measurable (fun y => f (projectRows B y)) :=
    hf.comp (continuous_projectRows B).measurable
  change (∫ x, f (projectRows U x) ∂stdGaussian (EuclideanSpace ℝ κ)) = _
  rw [← integral_map (continuous_projectRows U).measurable.aemeasurable hf.aestronglyMeasurable,
    heq, integral_map (continuous_projectRows B).measurable.aemeasurable hf.aestronglyMeasurable,
    ← map_pi_eq_stdGaussian, integral_map (by fun_prop) hproj.aestronglyMeasurable]
  exact probability_factor hb he

end PachSelection.Orthant

namespace PachSelection.FacetSimplex

open Finset Matrix MeasureTheory ProbabilityTheory Orthant
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => EuclideanSpace ℝ (Fin (n+1))

/-- Inward directions at a relative interior point of the face with
incident facets `I`, given by strict inequalities against the outward normals. -/
def inward (I : Finset ι) : Set E := {x | ∀ i ∈ I, T.u i ⬝ᵥ x.ofLp < 0}

/-- The normalized internal angle as defined by a standard Gaussian direction. -/
def directionAngle (I : Finset ι) : ℝ := (stdGaussian E).real (T.inward I)

lemma measurable_inward (I : Finset ι) : MeasurableSet (T.inward I) := by
  have he : T.inward I = ⋂ i : ↥I, {x : E | T.u i.val ⬝ᵥ x.ofLp < 0} := by
    ext x
    simp [inward]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_lt (show Measurable (fun x : E => T.u i.val ⬝ᵥ x.ofLp) by
    unfold dotProduct; fun_prop) measurable_const

/-- Paper, *Angles along higher faces*: a standard Gaussian direction lies in
the inward halfspaces with precisely the orthant probability of the Gram block. -/
theorem directionAngle_eq (I : Finset ι) (hc : I.card < n+2) :
    T.directionAngle I = T.internalAngle I := by
  let U : Matrix (↥I) (Fin (n+1)) ℝ := Matrix.of fun i => -T.u i.val
  have hrow (i : ↥I) (x : E) : (U *ᵥ x.ofLp) i = -(T.u i.val ⬝ᵥ x.ofLp) :=
    neg_dotProduct _ _
  have hu : U * Uᵀ = block I T.weights.covariance := by
    ext i j
    change (-T.u i.val) ⬝ᵥ (-T.u j.val) = T.weights.covariance i.val j.val
    rw [neg_dotProduct_neg, T.gram]
  rw [directionAngle, ← integral_indicator_one (T.measurable_inward I), T.internalAngle_eq,
    FacetWeights.angle, ← projection_probability (T.gram_positive I hc) hu]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (T.inward I).indicator (1 : E → ℝ) x = positiveMask (U *ᵥ x.ofLp)
  by_cases hx : x ∈ T.inward I
  · rw [Set.indicator_of_mem hx, Pi.one_apply, positiveMask]
    exact (prod_eq_one fun i _ => ite_eq_left (by rw [hrow]; exact neg_pos.mpr (hx _ i.property))).symm
  · rw [Set.indicator_of_notMem hx, positiveMask]
    change ¬∀ i ∈ I, T.u i ⬝ᵥ x.ofLp < 0 at hx
    obtain ⟨i,hx'⟩ := not_forall.mp hx
    obtain ⟨hi,h⟩ := not_imp.mp hx'
    symm
    apply prod_eq_zero (mem_univ (⟨i,hi⟩ : ↥I))
    rw [hrow, ite_eq_right (fun h' => h (neg_pos.mp h'))]

end PachSelection.FacetSimplex
