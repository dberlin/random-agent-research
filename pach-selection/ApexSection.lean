module

public import ApexGapReduction
import all PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset Module Submodule ApexSlope.Bary ApexProfile
open scoped RealInnerProductSpace Classical

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {z : V (m+1)}

/-- A choice of orthonormal transverse coordinates. -/
abbrev Frame (z : V (m+1)) := V m ≃ₗᵢ[ℝ] (ℝ ∙ z)ᗮ

def frame (hz : ‖z‖ = 1) : Frame z := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hd := (ℝ ∙ z).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton nz,finrank_euclideanSpace_fin] at hd
  have he : finrank ℝ (ℝ ∙ z)ᗮ = m := by omega
  exact ((stdOrthonormalBasis ℝ (ℝ ∙ z)ᗮ).reindex (finCongr he)).repr.symm

def embed (e : Frame z) (x : V m) : V (m+1) := e x

theorem embed_injective (e : Frame z) : Function.Injective (embed e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem embed_zero (e : Frame z) : embed e 0 = 0 := by simp [embed]

theorem embed_add (e : Frame z) (x y : V m) : embed e (x+y) = embed e x + embed e y := by
  simp [embed]

theorem embed_smul (e : Frame z) (a : ℝ) (x : V m) : embed e (a • x) = a • embed e x := by
  simp [embed]

theorem embed_orth (e : Frame z) (x : V m) : ⟪z,embed e x⟫ = 0 :=
  (mem_orthogonal_singleton_iff_inner_right.mp (e x).property)

theorem embed_norm (e : Frame z) (x : V m) : ‖embed e x‖ = ‖x‖ := e.norm_map x

theorem embed_sum (e : Frame z) {n : ℕ} (v : Fin n → V m) :
    embed e (∑ i, v i) = ∑ i, embed e (v i) := by
  simp [embed]

def trans (e : Frame z) (hz : ‖z‖ = 1) (x : V (m+1)) :=
  e.symm ⟨x - ⟪z,x⟫ • z,mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]; ring)⟩

theorem embed_trans (e : Frame z) (hz : ‖z‖ = 1) (x : V (m+1)) :
    embed e (trans e hz x) = x - ⟪z,x⟫ • z := by
  unfold embed trans
  rw [LinearIsometryEquiv.apply_symm_apply]

def plane (e : Frame z) (s : ℝ) (x : V m) := s • z + embed e x

theorem plane_inner (e : Frame z) (hz : ‖z‖ = 1) (s : ℝ) (x : V m) :
    ⟪z,plane e s x⟫ = s := by
  rw [plane,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz,embed_orth]
  ring

theorem plane_norm (e : Frame z) (hz : ‖z‖ = 1) (s : ℝ) (x : V m) :
    ‖plane e s x‖^2 = s^2 + ‖x‖^2 := by
  rw [plane,norm_add_sq_real,real_inner_smul_left,embed_orth,norm_smul,embed_norm,
    hz,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem plane_preserving (e : Frame z) (hz : ‖z‖ = 1) :
    MeasurePreserving (Function.uncurry (plane e)) volume volume := by
  let W := ℝ ∙ z
  let f : ℝ →ₗ[ℝ] W := {
    toFun := fun t => ⟨t • z,Submodule.smul_mem W t (Submodule.mem_span_singleton_self _)⟩
    map_add' := fun a b => Subtype.ext (add_smul a b z)
    map_smul' := fun a b => Subtype.ext (mul_smul a b z) }
  have nf (s : ℝ) : ‖f s‖ = ‖s‖ := by
    change ‖s • z‖ = ‖s‖
    rw [norm_smul,hz,mul_one]
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply sub_eq_zero.mp
      rw [← norm_eq_zero,← nf,map_sub,h,sub_self,norm_zero]
    · intro w
      obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp w.property
      exact ⟨s,Subtype.ext hs⟩
  let l : ℝ ≃ₗᵢ[ℝ] W := { toLinearEquiv := LinearEquiv.ofBijective f hf, norm_map' := nf }
  have hp := W.orthogonalDecomposition.symm.measurePreserving.comp (WithLp.volume_preserving_toLp W Wᗮ)
  rw [Measure.volume_eq_prod ℝ (V m)]
  have h := l.measurePreserving.prod e.measurePreserving
  rw [← Measure.volume_eq_prod W Wᗮ] at h
  exact hp.comp h

def slice (e : Frame z) (S : Set (V (m+1))) (s : ℝ) := (plane e s) ⁻¹' S

theorem slice_formula (e : Frame z) (hz : ‖z‖ = 1) {S : Set (V (m+1))} (hS : IsCompact S) :
    Integrable (fun s => volume.real (slice e S s)) ∧
    volume.real S = ∫ s, volume.real (slice e S s) := by
  let f := S.indicator (fun _ => (1:ℝ))
  let g := f ∘ Function.uncurry (plane e)
  have hp := plane_preserving e hz
  have hf : Integrable f := (integrable_indicator_iff hS.measurableSet).mpr
    (integrableOn_const hS.measure_lt_top.ne)
  have hg : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    rw [← hp.map_eq] at hf
    exact hf.comp_measurable hp.measurable
  have eq (s : ℝ) : (∫ x, g (s,x)) = volume.real (slice e S s) := by
    have hs : MeasurableSet (slice e S s) := hS.measurableSet.preimage
      (hp.measurable.comp (measurable_const.prodMk measurable_id))
    rw [← integral_indicator_one hs]
    rfl
  have hv := hg.integral_prod_left
  simp_rw [eq] at hv
  refine ⟨hv,?_⟩
  have h : (∫ y, f y) = ∫ u, g u := by
    have a := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map _ volume) from hp.map_eq.symm ▸ hf.1)
    rw [hp.map_eq] at a
    exact a
  rw [← integral_indicator_one hS.measurableSet,show S.indicator 1 = f from rfl,h,
    Measure.volume_eq_prod,integral_prod _ hg]
  simp_rw [eq]

theorem actual_compact (p : V (m+1)) (M : Edge (m+1)) : IsCompact (actual p M) := by
  apply (show IsCompact (body (m+1) 1) from coeffBody_compact _ _).image
  exact continuous_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.continuous.comp
    M.toLin'.continuous_of_finiteDimensional)

theorem actual_volume (p : V (m+1)) (M : Edge (m+1)) :
    volume.real (actual p M) = |M.det| / ((m+1).factorial:ℝ) := by
  have he : (fun y => p + y) ⁻¹' actual p M = WithLp.ofLp ⁻¹' (M.toLin' '' body (m+1) 1) := by
    ext y
    simp only [Set.mem_preimage,actual,Set.mem_image,add_right_inj]
    apply exists_congr; intro u
    exact and_congr_right fun _ => ⟨fun h => congrArg WithLp.ofLp h,
      fun h => by rw [edgeMap,h,WithLp.toLp_ofLp]⟩
  have vol : volume.real (body (m+1) 1) = 1/((m+1).factorial:ℝ) := coeff_simplex_volume _
  rw [Measure.real,← measure_preimage_add volume p,he,
    (PiLp.volume_preserving_ofLp (Fin (m+1))).measure_preimage_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← Measure.real,vol,mul_one_div]

#check plane_preserving
#check slice_formula
#check actual_volume
#print axioms slice_formula
#print axioms actual_volume

end PachSelection.ApexSection
