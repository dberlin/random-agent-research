module

public import PachPolarModel

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)
abbrev Change (m : ℕ) := V m ≃ₗ[ℝ] V m

def shape (L : Change m) : ι → V m := fun i => L (w i)

def model (m : ℕ) := simplex (fun i : Fin (m+1) => w i)

lemma model_closed (m : ℕ) : IsCompact (model m) := by
  rw [model,simplex_hull]
  exact (Set.finite_range _).isCompact_convexHull ℝ

lemma model_interior (m : ℕ) : (0 : V m) ∈ interior (model m) := by
  rw [mem_interior_iff_mem_nhds]
  have h (i : Fin (m+1)) : ∀ᶠ x : V m in nhds 0, -(1:ℝ)/(m+1) ≤ ⟪w i,x⟫ := by
    have hc : Continuous (fun x : V m => ⟪w i,x⟫) := by fun_prop
    have hn : -(1:ℝ)/(m+1) < ⟪w i,(0 : V m)⟫ := by
      rw [inner_zero_right]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact hc.continuousAt (le_mem_nhds hn)
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  exact (w_membership x).mpr hx

lemma model_positive (m : ℕ) : 0 < volume.real (model m) := by
  apply ENNReal.toReal_pos _ (model_closed m).measure_lt_top.ne
  exact ((isOpen_interior.measure_pos volume ⟨0,model_interior m⟩).trans_le
    (measure_mono interior_subset)).ne'

lemma shape_image (L : Change m) : simplex (shape L) = L '' model m := by
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,⟨c,hc,rfl⟩,by simp [shape,map_sum]⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨c,hc,by simp [shape,map_sum]⟩

lemma shape_volume (L : Change m) : volume.real (simplex (shape L)) =
    |LinearMap.det L.toLinearMap| * volume.real (model m) := by
  rw [shape_image]
  change volume.real (L.toLinearMap '' model m) = _
  rw [Measure.real,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

lemma change_det_ne (L : Change m) : LinearMap.det L.toLinearMap ≠ 0 := by
  exact L.isUnit_det'.ne_zero

lemma shape_positive (L : Change m) : 0 < volume.real (simplex (shape L)) := by
  rw [shape_volume]
  exact mul_pos (abs_pos.mpr (change_det_ne L)) (model_positive m)

lemma centered_sum {v : ι → V (m+1)} (h : univ.centroid ℝ v = 0) : ∑ i, v i = 0 := by
  rw [Finset.centroid_def,Finset.affineCombination_eq_linear_combination _ _ _
    (univ.sum_centroidWeights_eq_one_of_nonempty ℝ univ_nonempty)] at h
  simp only [centroidWeights_apply,← smul_sum,card_univ,Fintype.card_fin] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

/-- The change of variables taking the canonical simplex to an actual
centered section. Invertibility follows from affine independence because
the coordinate functionals of the canonical tight frame sum to zero. -/
theorem realizes {z : V (m+1)} (hz : ‖z‖ = 1) (e : Frame z) (v : ι → V (m+1))
    (hi : AffineIndependent ℝ v) (hc : univ.centroid ℝ v = 0) (ho : ∀ i, ⟪z,v i⟫ = 0) :
    ∃ L : Change m, ∀ i, embed e (shape L i) = v i := by
  let a (i : ι) := trans e hz (v i)
  have he (i : ι) : embed e (a i) = v i := by rw [show a i = trans e hz (v i) from rfl,
    embed_trans,ho,zero_smul,sub_zero]
  let F : V m →ₗ[ℝ] V m := {
    toFun := fun x => ∑ i : ι, ⟪w i,x⟫ • a i
    map_add' := by intro x y; simp only [inner_add_right,add_smul,sum_add_distrib]
    map_smul' := by intro r x; simp only [real_inner_smul_right,smul_sum,mul_smul,RingHom.id_apply] }
  have hF (x : V m) : embed e (F x) = ∑ i : ι, ⟪w i,x⟫ • v i := by
    change embed e (∑ i : ι, ⟪w i,x⟫ • a i) = _
    rw [embed_sum]
    simp only [embed_smul,he]
  have ker (x : V m) (hx : F x = 0) : x = 0 := by
    let b (i : ι) := ⟪w i,x⟫
    have hs : ∑ i, b i = 0 := by unfold b; rw [← sum_inner,w_sum,inner_zero_left]
    have h₀ : univ.weightedVSub v b = 0 := by
      rw [weightedVSub_eq_linear_combination univ (p := v) hs]
      exact (hF x).symm.trans (by rw [hx,embed_zero])
    have hb := (affineIndependent_iff_of_fintype ℝ v).mp hi b hs h₀
    calc
      x = ∑ i, b i • w i := (w_expansion x).symm
      _ = 0 := by simp [hb]
  have hin : Function.Injective F := by
    intro x y hxy
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,hxy,sub_self]))
  let L := LinearEquiv.ofBijective F ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩
  refine ⟨L,fun i => ?_⟩
  change embed e (F (w i)) = _
  rw [hF]
  simp only [w_gram,sub_smul,ite_smul,one_smul,zero_smul,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true,← smul_sum,centered_sum hc,smul_zero,sub_zero]

end PachSelection.PolarComparison
