module

public import VolumeVariation

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [Fintype α] in
def facetPrism (u : α → E) (h : α → ℝ) (i : α) (t : ℝ) : Set E :=
  {x | ⟪u i, x⟫ ∈ Icc (0 : ℝ) 1 ∧ ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≤ h j}

/-- Sum of facet areas in the unit-height orthogonal prism convention. -/
noncomputable def polySurface (u : α → E) (h : α → ℝ) : ℝ :=
  ∑ i, volume.real (facetPrism u h i (h i))

theorem facetPrism_measurable (u : α → E) (h : α → ℝ) (i : α) (t : ℝ) :
    MeasurableSet (facetPrism u h i t) := by
  have hs : MeasurableSet {x : E | ⟪u i, x⟫ ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (innerSL ℝ (u i)).continuous.measurable
  have ha : MeasurableSet {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≤ h j} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
    unfold slicePoint
    fun_prop
  exact hs.inter ha

omit [Fintype α] in
theorem facetPrism_subset {u : α → E} (hu : ∀ i, ‖u i‖ = 1) {h a : α → ℝ}
    {R : ℝ} (hR : polyhedron u (fun j => h j + 1) ⊆ Metric.closedBall 0 R) (i : α)
    (ha : ∀ j, a j ≤ h j + 1) {t : ℝ} (ht : t ≤ h i + 1) : facetPrism u a i t ⊆ slabBase (u i) R := by
  intro x hx
  refine slice_in_base (hu i) hx.1 (s := t) (mem_closedBall_zero_iff.mp (hR ?_))
  intro j
  by_cases hj : j = i
  · rw [hj, slicePoint_projection (hu i)]
    exact ht
  exact (hx.2 j hj).trans (ha j)

omit [Fintype α] in
theorem prism_no_ties {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {z : E} (hz : ∀ j, ⟪u j, z⟫ < h j) (i j : α) (hji : j ≠ i) :
    ∀ᵐ x ∂(volume : Measure E), ⟪u j, slicePoint (u i) x (h i)⟫ ≠ h j := by
  by_cases he : u j - ⟪u j, u i⟫ • u i = 0
  · have he' := sub_eq_zero.mp he
    have hnorm := congrArg norm he'
    rw [norm_smul, Real.norm_eq_abs, hu, hu, mul_one] at hnorm
    have heq : u j = -u i := by
      rcases le_total 0 ⟪u j, u i⟫ with h | h
      · rw [abs_of_nonneg h] at hnorm
        rw [← hnorm, one_smul] at he'
        exact False.elim (hji (hinj he'))
      · rw [abs_of_nonpos h] at hnorm
        have hneg : ⟪u j, u i⟫ = -1 := by linarith only [hnorm]
        rw [hneg, neg_one_smul] at he'
        exact he'
    have hj := hz j
    rw [heq, inner_neg_left] at hj
    refine Eventually.of_forall fun x => ?_
    rw [heq, inner_neg_left, slicePoint_projection (hu i)]
    exact (lt_trans (neg_lt_neg (hz i)) hj).ne
  · apply ae_iff.mpr
    apply volume_ac_standard d
    refine measure_mono_null ?_ (standard_nonzero_hyperplane_null he (h j - h i * ⟪u j, u i⟫))
    intro x hx
    have hh := not_not.mp hx
    rw [slicePoint_inner] at hh
    exact eq_sub_of_add_eq hh

theorem prism_mass_limit {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {z : E} (hz : ∀ j, ⟪u j, z⟫ < h j) {R : ℝ}
    (hR : polyhedron u (fun j => h j + 1) ⊆ Metric.closedBall 0 R) (i : α)
    {a : ℝ → α → ℝ} (ha : ∀ j, Tendsto (fun s => a s j) (𝓝 0) (𝓝 (h j))) :
    Tendsto (fun p : ℝ × ℝ => volume.real (facetPrism u (a p.1) i p.2)) (𝓝 (0, h i))
      (𝓝 (volume.real (facetPrism u h i (h i)))) := by
  let B := slabBase (u i) R
  let A (p : ℝ × ℝ) := facetPrism u (a p.1) i p.2
  let F (p : ℝ × ℝ) := (A p).indicator (1 : E → ℝ)
  let G := (facetPrism u h i (h i)).indicator (1 : E → ℝ)
  have hf : Tendsto Prod.fst (𝓝 ((0 : ℝ), h i)) (𝓝 0) := continuous_fst.tendsto _
  have hs : Tendsto Prod.snd (𝓝 ((0 : ℝ), h i)) (𝓝 (h i)) := continuous_snd.tendsto _
  have hj (j : α) : Tendsto (fun p : ℝ × ℝ => a p.1 j) (𝓝 (0, h i)) (𝓝 (h j)) := (ha j).comp hf
  have hab : ∀ᶠ p in 𝓝 ((0 : ℝ), h i), A p ⊆ B := by
    have hall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, h i), ∀ j, a p.1 j ≤ h j + 1 := eventually_all.mpr fun j =>
      ((hj j).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h' => h'.le
    filter_upwards [hall, hs.eventually (gt_mem_nhds (lt_add_one _))] with p hp hpi
    exact facetPrism_subset hu hR i hp hpi.le
  have hb : ∀ᶠ p in 𝓝 ((0 : ℝ), h i), ∀ᵐ x ∂volume, ‖F p x‖ ≤ B.indicator (1 : E → ℝ) x := by
    filter_upwards [hab] with p hp
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ A p
    · simp [F, hx, hp hx]
    · by_cases h' : x ∈ B <;> simp [F, hx, h']
  have ht : ∀ᵐ x ∂(volume : Measure E), ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x (h i)⟫ ≠ h j :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (prism_no_ties hu hinj hz i j)
  have hl : ∀ᵐ x ∂volume, Tendsto (fun p => F p x) (𝓝 ((0 : ℝ), h i)) (𝓝 (G x)) := by
    filter_upwards [ht] with x hx
    have hall : ∀ᶠ p in 𝓝 ((0 : ℝ), h i), ∀ j, j ≠ i →
        (⟪u j, slicePoint (u i) x p.2⟫ ≤ a p.1 j ↔ ⟪u j, slicePoint (u i) x (h i)⟫ ≤ h j) := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun hji => ?_
      have hc : Continuous (fun t => ⟪u j, slicePoint (u i) x t⟫) := by unfold slicePoint; fun_prop
      have ht' := (hc.tendsto (h i)).comp hs
      rcases lt_or_gt_of_ne (hx j hji) with h' | h'
      · exact (ht'.eventually_lt (hj j) h').mono fun _ hp => iff_of_true hp.le h'.le
      · exact ((hj j).eventually_lt ht' h').mono fun _ hp => iff_of_false hp.not_ge h'.not_ge
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hall] with p hp
    have he : x ∈ A p ↔ x ∈ facetPrism u h i (h i) :=
      and_congr_right' (forall_congr' fun j => forall_congr' (hp j))
    by_cases hy : x ∈ A p
    · simp only [G, F, indicator_of_mem hy, indicator_of_mem (he.mp hy)]
    · simp only [G, F, indicator_of_notMem hy, indicator_of_notMem (mt he.mpr hy)]
  have hi : Integrable (B.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff (slabBase_measurable _ _)).mpr (integrableOn_const (slabBase_finite _ _))
  have hlim := tendsto_integral_filter_of_dominated_convergence (F := F) (f := G)
    (B.indicator (1 : E → ℝ)) (Eventually.of_forall fun _ =>
      (measurable_one.indicator (facetPrism_measurable _ _ _ _)).aestronglyMeasurable) hb hi hl
  unfold G F A at hlim
  simp only [integral_indicator_one (facetPrism_measurable _ _ _ _)] at hlim
  exact hlim

end GaussianOrthoplex
