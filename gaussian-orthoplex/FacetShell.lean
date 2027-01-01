module

public import FacetPrism

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem prism_shell_identity {u : α → E} (hu : ∀ i, ‖u i‖ = 1)
    (a : α → ℝ) (i : α) {s : ℝ} (hs : 0 < s) [DecidableEq α]
    (hfin : volume (polyhedron u (Function.update a i (a i + s))) ≠ ∞) :
    volume.real (polyhedron u (Function.update a i (a i + s))) - volume.real (polyhedron u a) =
      ∫ t in Ioc (a i) (a i + s), volume.real (facetPrism u a i t) := by
  let A := polyhedron u a
  let B := polyhedron u (Function.update a i (a i + s))
  let J := Ioc (a i) (a i + s)
  have hsub : A ⊆ B := by
    intro x hx j
    by_cases hj : j = i
    · subst j; rw [Function.update_self]; exact (hx i).trans (le_add_of_nonneg_right hs.le)
    rw [Function.update_of_ne hj]
    exact hx j
  have hm : MeasurableSet (B \ A) :=
    (polyhedron_measurable u (Function.update a i (a i + s))).diff (polyhedron_measurable u a)
  have hi : Integrable ((B \ A).indicator (1 : E → ℝ)) volume := (integrable_indicator_iff hm).mpr
    (integrableOn_const (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)))
  rw [← measureReal_sdiff hsub (polyhedron_measurable u a) hfin, ← integral_indicator_one hm,
    volume_slice_integral (hu i) hi, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he (x : E) : slicePoint (u i) x t ∈ B \ A ↔
      t ∈ J ∧ ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≤ a j := by
    constructor
    · rintro ⟨hb, ha⟩
      have hi' := hb i
      rw [slicePoint_projection (hu i), Function.update_self] at hi'
      have ho : ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≤ a j := fun j hj => by
        simpa only [Function.update_of_ne hj] using hb j
      refine ⟨⟨lt_of_not_ge fun h => ha ?_, hi'⟩, ho⟩
      intro j
      by_cases hj : j = i
      · rwa [hj, slicePoint_projection (hu i)]
      exact ho j hj
    · rintro ⟨ht, ho⟩
      constructor
      · intro j
        by_cases hj : j = i
        · subst j; rw [slicePoint_projection (hu i), Function.update_self]; exact ht.2
        rw [Function.update_of_ne hj]
        exact ho j hj
      · intro ha
        have hi' := ha i
        rw [slicePoint_projection (hu i)] at hi'
        exact ht.1.not_ge hi'
  change (∫ x, slabIntegrand (u i) ((B \ A).indicator (1 : E → ℝ)) (x, t)) =
    J.indicator (fun z => volume.real (facetPrism u a i z)) t
  by_cases ht : t ∈ J
  · rw [Set.indicator_of_mem ht, ← integral_indicator_one (facetPrism_measurable u a i t)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hy : ⟪u i, x⟫ ∈ Icc (0 : ℝ) 1
    · have hm' : slicePoint (u i) x t ∈ B \ A ↔ x ∈ facetPrism u a i t :=
        (he x).trans ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨ht, h.2⟩⟩
      by_cases hx : x ∈ facetPrism u a i t
      · simp only [slabIntegrand, indicator_of_mem hy, indicator_of_mem (hm'.mpr hx),
          indicator_of_mem hx, Pi.one_apply, mul_one]
      · simp only [slabIntegrand, indicator_of_notMem (mt hm'.mp hx), indicator_of_notMem hx, zero_mul]
    · have hx : x ∉ facetPrism u a i t := fun h => hy h.1
      simp only [slabIntegrand, indicator_of_notMem hy, indicator_of_notMem hx, mul_zero]
  · rw [Set.indicator_of_notMem ht]
    have hn (x : E) : slicePoint (u i) x t ∉ B \ A := fun h => ht ((he x).mp h).1
    simp only [slabIntegrand, Set.indicator_of_notMem (hn _), zero_mul, integral_zero]

theorem prism_average_limit {f : ℝ × ℝ → ℝ} {t C : ℝ}
    (h : Tendsto f (𝓝 (0, t)) (𝓝 C))
    (hm : ∀ s, Measurable (fun z => f (s, z))) :
    Tendsto (fun s => (∫ z in Ioc t (t+s), f (s, z)) / s) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (Metric.tendsto_nhds.mp h (ε/2) (half_pos hε))
  rw [Filter.Eventually, nhds_prod_eq, mem_prod_iff] at he
  obtain ⟨U, hU, V, hV, hsub⟩ := he
  have ha : Tendsto (fun s : ℝ => t+s) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun s : ℝ => t+s) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hb : Tendsto (fun _ : ℝ => t) (𝓝[>] 0) (𝓝 t) := tendsto_const_nhds
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin,
    tendsto_smallSets_iff.mp (hb.uIcc ha) V hV] with s hsu hs hsv
  have hs' : 0 < s := hs
  let J := Ioc t (t+s)
  have hj : volume.real J = s := by
    unfold J
    rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hs'.le), add_sub_cancel_left]
  have hf : volume J ≠ ∞ := ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioc_subset_Icc_self)
  have hbound (z : ℝ) (hz : z ∈ J) : ‖f (s,z) - C‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (show dist (f (s,z)) C < ε/2 from hsub
      (show (s,z) ∈ U ×ˢ V from ⟨hsu, hsv (Icc_subset_uIcc ⟨hz.1.le, hz.2⟩)⟩)).le
  have hi : IntegrableOn (fun z => f (s,z)) J volume := by
    refine (integrableOn_const (C := ε / 2 + ‖C‖) hf).integrable.mono'
      (hm s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hh := norm_add_le (f (s,z) - C) C
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add (hbound z hz) le_rfl)
  have hle := norm_setIntegral_le_of_norm_le_const (f := fun z => f (s,z) - C)
    (lt_top_iff_ne_top.mpr hf) hbound
  rw [integral_sub hi (integrableOn_const hf), setIntegral_const, smul_eq_mul, hj] at hle
  change dist ((∫ z in J, f (s,z)) / s) C < ε
  rw [dist_eq_norm, div_sub' hs'.ne', norm_div, Real.norm_of_nonneg hs'.le, div_lt_iff₀ hs']
  exact hle.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hs')

end GaussianOrthoplex
