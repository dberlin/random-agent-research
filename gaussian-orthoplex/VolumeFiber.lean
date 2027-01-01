module

public import VolumeSlice
public import PolyhedronPadding
public import FacetFreeze

@[expose] public section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def slabBase (p : E) (R : ℝ) : Set E :=
  {x | ⟪p, x⟫ ∈ Icc (0 : ℝ) 1 ∧ ‖x‖ ≤ 2 * R + 1}

theorem slabBase_measurable (p : E) (R : ℝ) : MeasurableSet (slabBase p R) :=
  (measurableSet_Icc.preimage (innerSL ℝ p).continuous.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

theorem slabBase_finite (p : E) (R : ℝ) : volume (slabBase p R) ≠ ∞ := by
  refine ne_top_of_le_ne_top (isCompact_closedBall (0 : E) (2 * R + 1)).measure_lt_top.ne
    (measure_mono ?_)
  exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem slice_height_le {p : E} (hp : ‖p‖ = 1) (x : E) (s : ℝ) : |s| ≤ ‖slicePoint p x s‖ := by
  simpa only [hp, one_mul, slicePoint_projection hp] using abs_real_inner_le_norm p (slicePoint p x s)

theorem slice_in_base {p : E} (hp : ‖p‖ = 1) {x : E} {s R : ℝ}
    (hx : ⟪p, x⟫ ∈ Icc (0 : ℝ) 1) (hy : ‖slicePoint p x s‖ ≤ R) : x ∈ slabBase p R := by
  refine ⟨hx, ?_⟩
  have h : slicePoint p x s - s • p + ⟪p, x⟫ • p = x := by unfold slicePoint; abel
  have h₁ := norm_add_le (slicePoint p x s - s • p) (⟪p, x⟫ • p)
  have h₂ := norm_sub_le (slicePoint p x s) (s • p)
  rw [h, norm_smul, Real.norm_of_nonneg hx.1, hp, mul_one] at h₁
  rw [norm_smul, Real.norm_eq_abs, hp, mul_one] at h₂
  linarith only [h₁, h₂, hx.2, hy, slice_height_le hp x s]

noncomputable def volumeFiber (p : E) (v : I → E) (a : I → ℝ) (x : E) : ℝ :=
  ∫ s, (polyhedron v a).indicator (1 : E → ℝ) (slicePoint p x s)

theorem volumeFiber_integral {p : E} (hp : ‖p‖ = 1) {v : I → E} {a : I → ℝ} {R : ℝ}
    (hb : polyhedron v a ⊆ Metric.closedBall 0 R) :
    (∫ x in slabBase p R, volumeFiber p v a x) = volume.real (polyhedron v a) ∧
    IntegrableOn (volumeFiber p v a) (slabBase p R) volume := by
  let f := (polyhedron v a).indicator (1 : E → ℝ)
  have hm := polyhedron_measurable v a
  have hf : Integrable f volume := (integrable_indicator_iff hm).mpr (integrableOn_const
    (ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne (measure_mono hb)))
  obtain ⟨hi, he⟩ := slab_integrable_and_integral hp hf
  have hfun : (fun x => ∫ s, slabIntegrand p f (x, s)) = (slabBase p R).indicator (volumeFiber p v a) := by
    funext x
    by_cases hx : x ∈ slabBase p R
    · rw [Set.indicator_of_mem hx]
      simp only [slabIntegrand, Set.indicator_of_mem hx.1, mul_one, volumeFiber, f]
    rw [Set.indicator_of_notMem hx]
    have hz (s : ℝ) : slabIntegrand p f (x, s) = 0 := by
      by_cases h : ⟪p, x⟫ ∈ Icc (0 : ℝ) 1
      · have hn : slicePoint p x s ∉ polyhedron v a := fun hy =>
          hx (slice_in_base hp h (mem_closedBall_zero_iff.mp (hb hy)))
        simp only [slabIntegrand, f, Set.indicator_of_notMem hn, zero_mul]
      simp only [slabIntegrand, Set.indicator_of_notMem h, mul_zero]
    simp only [hz, integral_zero]
  have hbase := slabBase_measurable p R
  constructor
  · rw [integral_prod _ hi, hfun, integral_indicator hbase] at he
    exact he.trans (integral_indicator_one hm)
  · rw [← integrable_indicator_iff hbase, ← hfun]
    exact hi.integral_prod_left

private theorem volumeFiber_Iic {p : E} (hp : ‖p‖ = 1) {v : I → E} (a : I → ℝ) (i : I)
    (x : E) (b : ℝ) (hc : 0 < ⟪v i, p⟫) {R : ℝ}
    (hb : polyhedron v (Function.update a i b) ⊆ Metric.closedBall 0 R) :
    volumeFiber p v (Function.update a i b) x =
      (∫ s in Iic (cutEndpoint p (v i) x b), otherFlag p v a i x s) ∧
    IntegrableOn (otherFlag p v a i x) (Iic (cutEndpoint p (v i) x b)) volume := by
  let A := {s | slicePoint p x s ∈ polyhedron v (Function.update a i b)}
  have hm : MeasurableSet A := (polyhedron_measurable v _).preimage
    (show Measurable (slicePoint p x) by unfold slicePoint; fun_prop)
  have hf : volume A ≠ ∞ := by
    refine ne_top_of_le_ne_top (isCompact_Icc (a := -R) (b := R)).measure_lt_top.ne (measure_mono ?_)
    exact fun s hs => abs_le.mp ((slice_height_le hp x s).trans (mem_closedBall_zero_iff.mp (hb hs)))
  have he : (Iic (cutEndpoint p (v i) x b)).indicator (otherFlag p v a i x) =
      A.indicator (1 : ℝ → ℝ) := by
    funext s
    let y := slicePoint p x s
    have hi : ⟪v i, y⟫ ≤ b ↔ s ∈ Iic (cutEndpoint p (v i) x b) := by
      unfold y cutEndpoint
      rw [slicePoint_inner, mem_Iic, le_div_iff₀ hc]
      constructor <;> intro h <;> linarith only [h]
    have hall : s ∈ A ↔ s ∈ Iic (cutEndpoint p (v i) x b) ∧ ∀ j, j ≠ i → ⟪v j, y⟫ ≤ a j := by
      constructor
      · intro h
        exact ⟨hi.mp (by simpa only [Function.update_self] using h i),
          fun j hj => by simpa only [Function.update_of_ne hj] using h j⟩
      · rintro ⟨hs, h⟩ j
        by_cases hj : j = i
        · subst j; rw [Function.update_self]; exact hi.mpr hs
        rw [Function.update_of_ne hj]
        exact h j hj
    by_cases hs : s ∈ Iic (cutEndpoint p (v i) x b)
    · rw [Set.indicator_of_mem hs]
      simp [Set.indicator, hall, hs, otherFlag, y]
    · have hn : s ∉ A := fun h => hs (hall.mp h).1
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hs]
  constructor
  · rw [← integral_indicator measurableSet_Iic, he, volumeFiber]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [A, Set.indicator])
  · rw [← integrable_indicator_iff measurableSet_Iic, he, integrable_indicator_iff hm]
    exact integrableOn_const hf

theorem volumeFiber_sub {p : E} (hp : ‖p‖ = 1) {v : I → E} (a : I → ℝ) (i : I)
    (x : E) (b c : ℝ) (hc : 0 < ⟪v i, p⟫) {R : ℝ}
    (hb : polyhedron v (Function.update a i b) ⊆ Metric.closedBall 0 R)
    (hd : polyhedron v (Function.update a i c) ⊆ Metric.closedBall 0 R) :
    volumeFiber p v (Function.update a i c) x - volumeFiber p v (Function.update a i b) x =
      ∫ s in cutEndpoint p (v i) x b..cutEndpoint p (v i) x c, otherFlag p v a i x s := by
  obtain ⟨he, hi⟩ := volumeFiber_Iic hp a i x b hc hb
  obtain ⟨he', hi'⟩ := volumeFiber_Iic hp a i x c hc hd
  rw [he', he, intervalIntegral.integral_Iic_sub_Iic hi hi']

end GaussianOrthoplex
