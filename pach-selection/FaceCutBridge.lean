module

public import FaceCutProbability
public import FaceCutCentroid

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Spherical Orthant Finset Matrix MeasureTheory Real

/-- Three-dimensional noisy cut, in the rejection-complement form. `t`
is independent standard scalar noise, and `x` the full standard Gaussian
in three dimensions. `x` is *not* normalized in the threshold. The
normalization occurs only in the angular centroid. -/
def GaussianTripleCut (ι : Type) [DecidableEq ι] : Prop :=
  ∀ (I : Finset ι) (r : ι → ThreeVec), I.card = 3 →
    (∀ i ∈ I, r i ⬝ᵥ r i = 1) →
    (∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, r i ⬝ᵥ x = z i) →
    ∀ v : ThreeVec, v ⬝ᵥ v = 1 → 0 ≤ v ⬝ᵥ cutCentroid I r → ∀ u : ℝ, 0 ≤ u →
    (∫ t, ∫ x, (if u*(v ⬝ᵥ x) < t then (1:ℝ) else 0)*mask I r x ∂iid (Fin 3) ∂standard) ≤
      5/9*chance I r

variable {n : ℕ} {T : FacetSimplex n}
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} (F : T.CutFrame I)

lemma CutFrame.centroid (i : ι) (hi : i ∈ I) : 0 < F.rows i ⬝ᵥ cutCentroid I F.rows := by
  obtain ⟨x,hx⟩ := F.solve (fun _ => 1)
  exact centroid_positive I F.rows ⟨x,fun j hj => by rw [hx j hj]; norm_num⟩ i hi

lemma CutFrame.cut_bound (hc : GaussianTripleCut ι) (hI : I.card = 3) (v : ThreeVec)
    (hv : v ⬝ᵥ cutCentroid I F.rows < 0) (d : ℝ) (hd : 0 < d) :
    independentCut I F.rows v d ≤ 5/9*chance I F.rows := by
  let a := radius3 v
  have ha : 0 < a := by
    apply Real.sqrt_pos.mpr
    apply lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (v i))
    intro he
    have hz : v = 0 := dotProduct_self_eq_zero.mp he.symm
    rw [hz,zero_dotProduct] at hv
    exact lt_irrefl _ hv
  have hs : a^2 = v ⬝ᵥ v := Real.sq_sqrt (sum_nonneg fun i _ => mul_self_nonneg (v i))
  let w : ThreeVec := (-a⁻¹) • v
  have hw : w ⬝ᵥ w = 1 := by
    unfold w
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hs]
    field_simp
  have hm : 0 ≤ w ⬝ᵥ cutCentroid I F.rows := by
    unfold w
    rw [smul_dotProduct,smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hv.le
  have hr (i : ι) (hi : i ∈ I) : F.rows i ⬝ᵥ F.rows i = 1 := (F.gram i hi i hi).trans (T.unit i)
  have hh := hc I F.rows hI hr F.solve w hw hm (a/d) (by positivity)
  refine le_trans (le_of_eq ?_) hh
  unfold independentCut
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : a/d*(w ⬝ᵥ x) = -(v ⬝ᵥ x)/d := by
    unfold w; rw [smul_dotProduct,smul_eq_mul]; field_simp
  have ht : 0 < d*t+v ⬝ᵥ x ↔ a/d*(w ⬝ᵥ x) < t := by
    rw [he,div_lt_iff₀ hd]; constructor <;> intro h <;> linarith only [h]
  simp only [ht]

/-- Actual-facet bridge: one hypothesis on independent noise in dimension
three, with no simplex, edge-size or extension assumption built into it. -/
theorem noisy_cut_bridge (T : FacetSimplex n) (hn : 4 < n+2) (hc : GaussianTripleCut ι)
    (I : Finset ι) (hI : I.card = 3) :
    ∃ j ∉ I, T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I := by
  obtain ⟨F⟩ := T.cut_frame hI hn
  obtain ⟨j,hj,v,hv,hv',he⟩ := F.outside hI hn _ F.centroid
  refine ⟨j,hj,?_⟩
  rw [F.angle_insert hI hn hj he,angle_of_rows (by omega) F.gram]
  exact F.cut_bound hc hI v hv _ (Real.sqrt_pos.mpr (sub_pos.mpr hv'))

end PachSelection.FacetSimplex
