module

public import VolumeFiber
public import VolumeDensity
public import FacetRegular

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology WithLp
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem volume_ac_standard (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have ha : (volume : Measure (Fin d → ℝ)) ≪ Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
    rw [cartesian_gaussian_density]
    refine withDensity_absolutelyContinuous' (cartesianDensity_integrable d).aemeasurable.ennreal_ofReal ?_
    exact Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr
      (Finset.prod_pos fun _ _ => gaussianPDFReal_pos 0 1 _ one_ne_zero)).ne'
  have hp := PiLp.volume_preserving_toLp (Fin d)
  rw [← map_pi_eq_stdGaussian, ← hp.map_eq]
  exact ha.map hp.measurable

private theorem flat_strip {a b : ℝ → ℝ} {D : ℝ}
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 1)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 1))
    (hw : Tendsto (fun r => (b r - a r) / r) (𝓝[≠] 0) (𝓝 D))
    {f : ℝ → ℝ → ℝ} {c : ℝ} (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 1), f z.1 z.2 = c) :
    Tendsto (fun r => (∫ s in a r..b r, f r s) / r) (𝓝[≠] 0) (𝓝 (D * c)) := by
  refine (hw.mul_const c).congr' ?_
  rw [Filter.Eventually, nhds_prod_eq, mem_prod_iff] at h
  obtain ⟨U, hU, V, hV, hsub⟩ := h
  have hu : U ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds hU
  filter_upwards [hu, tendsto_smallSets_iff.mp (ha.uIcc hb) V hV] with r hr hs
  have he : (∫ s in a r..b r, f r s) = ∫ _ in a r..b r, c :=
    intervalIntegral.integral_congr fun s h' => hsub (show (r, s) ∈ U ×ˢ V from ⟨hr, hs h'⟩)
  rw [he, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem slab_flag_integral {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (i : I) {R : ℝ}
    (hR : polyhedron u (fun _ => 1) ⊆ Metric.closedBall 0 R) :
    (∫ x in slabBase (u i) R, otherFlag (u i) u (fun _ => 1) i x 1) = volumeSection u R i 1 := by
  let A := {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x 1⟫ ≤ 1}
  have hm : MeasurableSet A := (measurable_others u (fun _ => 1) i).preimage
    (show Measurable (fun x => slicePoint (u i) x 1) by unfold slicePoint; fun_prop)
  have he : slabBase (u i) R ∩ A = volumeSectionSet u R i 1 := by
    ext x
    constructor
    · rintro ⟨hx, ha⟩
      refine ⟨hx.1, mem_closedBall_zero_iff.mp (hR ?_), ha⟩
      intro j
      by_cases hj : j = i
      · rw [hj, slicePoint_projection (hu i)]
      exact ha j hj
    · rintro ⟨hx, hy, ha⟩
      exact ⟨slice_in_base (hu i) hx hy, ha⟩
  have hf : (fun x => otherFlag (u i) u (fun _ => 1) i x 1) = A.indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp [A, otherFlag, Set.indicator]
  rw [hf, setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, he, volumeSection]

theorem volume_single_variation {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : polyhedron u (fun _ => 1) ⊆ Metric.closedBall 0 R) (i : I)
    {v : ℝ → I → E} {a : ℝ → I → ℝ} {b c : ℝ → ℝ} {D : ℝ}
    (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)))
    (ha : ∀ j, Tendsto (fun r => a r j) (𝓝 0) (𝓝 1))
    (hb : Tendsto b (𝓝 0) (𝓝 1)) (hc : Tendsto c (𝓝 0) (𝓝 1))
    (hD : Tendsto (fun r => (c r - b r) / r) (𝓝[≠] 0) (𝓝 D))
    (hsub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ z ∈ ({b r, c r} : Set ℝ),
      polyhedron (v r) (Function.update (a r) i z) ⊆ Metric.closedBall 0 R) :
    Tendsto (fun r => (volume.real (polyhedron (v r) (Function.update (a r) i (c r))) -
      volume.real (polyhedron (v r) (Function.update (a r) i (b r)))) / r)
      (𝓝[≠] 0) (𝓝 (D * volumeSection u R i 1)) := by
  let F (r : ℝ) (x : E) := (volumeFiber (u i) (v r) (Function.update (a r) i (c r)) x -
    volumeFiber (u i) (v r) (Function.update (a r) i (b r)) x) / r
  let G (x : E) := D * otherFlag (u i) u (fun _ => 1) i x 1
  let μ := volume.restrict (slabBase (u i) R)
  have hi : ∀ᶠ r in 𝓝[≠] (0 : ℝ), Integrable (F r) μ := by
    filter_upwards [hsub] with r hr
    exact ((volumeFiber_integral (hu i) (hr (c r) (by simp))).2.integrable.sub
      (volumeFiber_integral (hu i) (hr (b r) (by simp))).2.integrable).div_const r
  have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < ⟪v r i, u i⟫ := by
    have hp : 0 < ⟪u i, u i⟫ := by rw [real_inner_self_eq_norm_sq, hu, one_pow]; exact zero_lt_one
    exact (((hv i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := u i))).eventually
      (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have hw := cutWidth_limit (hu i) (hv i) hD
  have hbound : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖F r x‖ ≤ |D| + 1 := by
    filter_upwards [he, hsub, hw.abs.eventually (gt_mem_nhds (lt_add_one |D|))] with r hr hsr hrr
    refine Eventually.of_forall fun x => ?_
    unfold F
    rw [volumeFiber_sub (hu i) (a r) i x (b r) (c r) hr (hsr _ (by simp)) (hsr _ (by simp)),
      norm_div, Real.norm_eq_abs r]
    refine (div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 1) ?_) (abs_nonneg _)).trans ?_
    · intro s _
      simp only [otherFlag, Set.indicator]
      split <;> simp
    · rw [one_mul, cutEndpoint_sub, ← abs_div]
      exact hrr.le
  have ht : ∀ᵐ x ∂μ, ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x 1⟫ ≠ 1 := by
    apply ae_restrict_of_ae
    exact ae_iff.mpr ((volume_ac_standard d) (ae_iff.mp (facet_no_ties hu hinj one_pos i)))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun r => F r x) (𝓝[≠] 0) (𝓝 (G x)) := by
    filter_upwards [ht] with x hx
    refine (flat_strip (cutEndpoint_limit (hu i) x (hv i) hb)
      (cutEndpoint_limit (hu i) x (hv i) hc) (D := D) ?_
      (f := fun r => otherFlag (u i) (v r) (a r) i x) (freeze_otherFlag i x hx hv ha)).congr' ?_
    · simpa only [cutEndpoint_sub] using hw
    · filter_upwards [he, hsub] with r hr hsr
      unfold F
      rw [volumeFiber_sub (hu i) (a r) i x (b r) (c r) hr (hsr _ (by simp)) (hsr _ (by simp))]
  have hconst : Integrable (fun _ => |D| + 1) μ := integrableOn_const (slabBase_finite (u i) R)
  have hl := tendsto_integral_filter_of_dominated_convergence (F := F) (f := G)
    (fun _ => |D| + 1) (hi.mono fun _ h => h.aestronglyMeasurable) hbound hconst hlim
  have hG : (∫ x, G x ∂μ) = D * volumeSection u R i 1 := by
    unfold G μ
    rw [integral_const_mul, slab_flag_integral hu i hR]
  rw [hG] at hl
  refine hl.congr' ?_
  filter_upwards [hsub] with r hr
  obtain ⟨h₁, hi₁⟩ := volumeFiber_integral (hu i) (hr (c r) (by simp))
  obtain ⟨h₂, hi₂⟩ := volumeFiber_integral (hu i) (hr (b r) (by simp))
  unfold F μ
  rw [integral_div, integral_sub hi₁ hi₂, h₁, h₂]

end GaussianOrthoplex
