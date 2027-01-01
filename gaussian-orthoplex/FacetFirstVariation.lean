module

public import FacetShell
public import OffsetBounded
public import VolumeBounded

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal Pointwise

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem prism_section_measurable (u : α → E) (h : α → ℝ) (i : α) :
    Measurable (fun t => volume.real (facetPrism u h i t)) := by
  have hm : MeasurableSet {z : ℝ × E | ⟪u i, z.2⟫ ∈ Icc (0 : ℝ) 1 ∧
      ∀ j, j ≠ i → ⟪u j, slicePoint (u i) z.2 z.1⟫ ≤ h j} := by
    have hs : MeasurableSet {z : ℝ × E | ⟪u i, z.2⟫ ∈ Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage (measurable_const.inner measurable_snd)
    have ha : MeasurableSet {z : ℝ × E | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) z.2 z.1⟫ ≤ h j} := by
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
      unfold slicePoint
      fun_prop
    exact hs.inter ha
  exact (measurable_measure_prodMk_left (ν := (volume : Measure E)) hm).ennreal_toReal

theorem prism_first_variation {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {z : E} (hz : ∀ j, ⟪u j, z⟫ < h j) {R : ℝ}
    (hR : polyhedron u (fun j => h j + 1) ⊆ Metric.closedBall 0 R) :
    Tendsto (fun s => (volume.real (polyhedron u (fun j => h j + s)) - volume.real (polyhedron u h)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (polySurface u h)) := by
  classical
  let a (J : Finset α) (s : ℝ) (j : α) := if j ∈ J then h j + s else h j
  let V (J : Finset α) (s : ℝ) := volume.real (polyhedron u (a J s))
  have hfin (J : Finset α) {s : ℝ} (hs : s < 1) : volume (polyhedron u (a J s)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne (measure_mono ?_)
    intro x hx
    apply hR
    intro j
    refine (hx j).trans ?_
    unfold a
    split <;> linarith only [hs]
  have hlim (J : Finset α) : Tendsto (fun s => (V J s - volume.real (polyhedron u h)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ J, volume.real (facetPrism u h i (h i)))) := by
    induction J using Finset.induction_on with
    | empty =>
      have he (s : ℝ) : a ∅ s = h := by funext j; simp [a]
      simp only [V, he, sub_self, zero_div, Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i J hi ih =>
      have ha (j : α) : Tendsto (fun s => a J s j) (𝓝 0) (𝓝 (h j)) := by
        by_cases hj : j ∈ J
        · have hc : Continuous (fun s : ℝ => h j + s) := by fun_prop
          simpa only [a, ite_eq_left hj, add_zero] using hc.tendsto 0
        · simp only [a, ite_eq_right hj]; exact tendsto_const_nhds
      have hstep : Tendsto (fun s => (V (insert i J) s - V J s) / s) (𝓝[>] (0 : ℝ))
          (𝓝 (volume.real (facetPrism u h i (h i)))) := by
        refine (prism_average_limit (prism_mass_limit hu hinj hz hR i ha)
          (fun s => prism_section_measurable u (a J s) i)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
        have h₀ : a J s i = h i := by simp [a, hi]
        have he : Function.update (a J s) i (a J s i + s) = a (insert i J) s := by
          funext j
          by_cases hj : j = i
          · subst j; simp [a, hi]
          · simp [a, hj]
        have hf : volume (polyhedron u (Function.update (a J s) i (a J s i + s))) ≠ ∞ := by
          rw [he]
          exact hfin _ hs'
        have hh := prism_shell_identity hu (a J s) i (show 0 < s from hs) hf
        rw [he, h₀] at hh
        exact congrArg (fun y => y / s) hh.symm
      rw [Finset.sum_insert hi]
      refine (hstep.add ih).congr' (Eventually.of_forall fun s => ?_)
      ring
  have hfull (s : ℝ) : a Finset.univ s = fun j => h j + s := by funext j; simp [a]
  simpa only [polySurface, V, hfull] using hlim Finset.univ

theorem polySurface_first_variation {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) :
    Tendsto (fun s => (volume.real (polyhedron u (fun j => h j + s)) - volume.real (polyhedron u h)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (polySurface u h)) := by
  have hp := tangent_finite_of_inball hu hr hx hf
  have hb : Metric.closedBall 0 1 ⊆ polyhedron u (fun _ => 1) := by
    intro y hy i
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (u i) y)
    rw [hu, one_mul] at hle
    exact hle.trans (mem_closedBall_zero_iff.mp hy)
  obtain ⟨M, hM⟩ := (finite_range h).bddAbove
  let c := max (M+1) 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd := (inball_finite_volume_bounded one_pos hb hp).smul₀ c
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbd
  refine prism_first_variation hu hinj (z := x) (R := R) ?_ ?_
  · intro i
    have hm : x + r • u i ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, hu, mul_one]
    have hh := hx hm i
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hh
    exact (lt_add_of_pos_right _ hr).trans_le hh
  · intro y hy
    apply hR
    refine mem_smul_set.mpr ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    intro i
    rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hc, one_mul]
    exact (hy i).trans ((add_le_add (hM (mem_range_self i)) le_rfl).trans (le_max_left _ _))

end GaussianOrthoplex
