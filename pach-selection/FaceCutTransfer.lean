module

public import FaceCutFunctionals
public import FaceCutLocalized

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open ApexSection PolarComparison Spherical Orthant Orthant.Localization Orthant.ChiThree MeasureTheory Real WithLp
open scoped RealInnerProductSpace

lemma threshold_shortfall {ι : Type} (I : Finset ι) (r : ι → ThreeVec) (v : ThreeVec) (u d : ℝ) :
    (∫ x, (d-success (u*(v ⬝ᵥ x)))*mask I r x ∂iid (Fin 3)) =
      d*chance I r - ∫ x, success (u*(v ⬝ᵥ x))*mask I r x ∂iid (Fin 3) := by
  have hm : Measurable (fun x : ThreeVec => success (u*(v ⬝ᵥ x))) :=
    cdf_cont.measurable.comp (by unfold dotProduct; fun_prop)
  have hi : Integrable (fun x => success (u*(v ⬝ᵥ x))*mask I r x) (iid (Fin 3)) := by
    refine (mask_integrable I r).bdd_mul hm.aestronglyMeasurable (c := 1) ?_
    filter_upwards with x
    rw [norm_of_nonneg (success_pos _).le]
    exact cdf_le _
  simp_rw [sub_mul]
  rw [integral_sub ((mask_integrable I r).const_mul _) hi,integral_const_mul,chance]

lemma cut_shortfall {ι : Type} (I : Finset ι) (r : ι → ThreeVec) (v : ThreeVec) (u : ℝ) :
    (∫ x, (4/9-success (u*(v ⬝ᵥ x)))*mask I r x ∂iid (Fin 3)) =
      4/9*chance I r - ∫ x, success (u*(v ⬝ᵥ x))*mask I r x ∂iid (Fin 3) :=
  threshold_shortfall I r v u (4/9)

/-- The CDF law is for a three-dimensional Gaussian, not for a Gaussian on
an affine slice.  The normalization occurs only in the centroid hypothesis. -/
theorem triple_of_planar (law : ∀ {K : Set Orthant.Localization.Plane}, IsCompact K → Convex ℝ K → 0 < volume.real K →
    ∀ L : Orthant.Localization.Plane →L[ℝ] ℝ, ∀ c : ℝ, ∀ {u : ℝ}, 0 ≤ u → 0 ≤ (∫ z in K, moment L c z) →
    (∫ z in K, loss L c u z) ≤ 0)
    (ι : Type) [DecidableEq ι] : GaussianTripleMean ι := by
  intro I r hc hr hs v _ hz u hu
  obtain ⟨T⟩ := chart_exists hc hs
  let w : Space := toLp 2 v
  have hm : 0 ≤ ∫ y in simplex (shape T.L), moment (T.axis w) ⟪w,T.z⟫ y := by
    apply nonneg_of_mul_nonneg_right _ cutScale_pos
    rw [← T.pair_test hr w]
    exact hz
  have hv : Convex ℝ (simplex (shape T.L)) := by rw [simplex_hull]; exact convex_convexHull _ _
  have he := law (shape_compact T.L) hv (shape_positive T.L) _ _ hu hm
  have h := T.noise_test hr w u
  rw [cut_shortfall] at h
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonneg_of_nonpos cutScale_pos.le he))

theorem gaussian_triple_mean (fg : FradeliziGuedon) (bm : PlanarBrunn)
    (ι : Type) [DecidableEq ι] : GaussianTripleMean ι :=
  triple_of_planar (planar_cut fg bm) ι

theorem gaussian_triple_cut (fg : FradeliziGuedon) (bm : PlanarBrunn)
    (ι : Type) [DecidableEq ι] : GaussianTripleCut ι := cut_of_mean (gaussian_triple_mean fg bm ι)

theorem localized_extension {n : ℕ} (T : FacetSimplex n) (hn : 4 < n+2)
    (fg : FradeliziGuedon) (bm : PlanarBrunn) (I : Finset (Fin (n+2))) (hI : I.card = 3) :
    ∃ j ∉ I, T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I :=
  T.noisy_cut_bridge hn (gaussian_triple_cut fg bm _) I hI

end PachSelection.FacetSimplex
