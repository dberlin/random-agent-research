module

public import CountFacetFreeze
public import CountFacetRegular

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem offset_single_variation {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (i : I) {v : ℝ → I → E} {a : ℝ → I → ℝ} {b c : ℝ → ℝ} {D : ℝ}
    (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)))
    (ha : ∀ j, Tendsto (fun r => a r j) (𝓝 0) (𝓝 t))
    (hb : Tendsto b (𝓝 0) (𝓝 t)) (hc : Tendsto c (𝓝 0) (𝓝 t))
    (hD : Tendsto (fun r => (c r - b r) / r) (𝓝[≠] 0) (𝓝 D)) :
    Tendsto (fun r => (offsetMass (v r) (Function.update (a r) i (c r)) -
      offsetMass (v r) (Function.update (a r) i (b r))) / r)
      (𝓝[≠] 0) (𝓝 (D * (gaussianPDFReal 0 1 t * facetSection u t i t))) := by
  let F (r : ℝ) (x : E) := (cutFiber (u i) (v r) (Function.update (a r) i (c r)) x -
    cutFiber (u i) (v r) (Function.update (a r) i (b r)) x) / r
  let G (x : E) := D * (gaussianPDFReal 0 1 t * otherFlag (u i) u (fun _ => t) i x t)
  have hi (r : ℝ) : Integrable (F r) (stdGaussian E) :=
    ((cutFiber_integral (hu i) (v r) (Function.update (a r) i (c r))).2.sub
      (cutFiber_integral (hu i) (v r) (Function.update (a r) i (b r))).2).div_const r
  have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < ⟪v r i, u i⟫ := by
    have hpos : 0 < ⟪u i, u i⟫ := by rw [real_inner_self_eq_norm_sq, hu, one_pow]; exact zero_lt_one
    exact (((hv i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := u i))).eventually
      (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  have hw := cutWidth_limit (hu i) (hv i) hD
  have hbound : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂stdGaussian E,
      ‖F r x‖ ≤ gaussianPDFReal 0 1 0 * (|D| + 1) := by
    filter_upwards [he, hw.abs.eventually (gt_mem_nhds (lt_add_one |D|))] with r hr hrr
    refine Eventually.of_forall fun x => ?_
    unfold F
    rw [cutFiber_sub (a r) i x (b r) (c r) hr]
    refine (strip_bound _ _ _ (f := otherFlag (u i) (v r) (a r) i x) ?_).trans ?_
    · intro s
      simp only [otherFlag, Set.indicator]
      split <;> simp
    · rw [cutEndpoint_sub]
      exact mul_le_mul_of_nonneg_left hrr.le (gaussianPDFReal_nonneg _ _ _)
  have hlim : ∀ᵐ x ∂stdGaussian E, Tendsto (fun r => F r x) (𝓝[≠] 0) (𝓝 (G x)) := by
    filter_upwards [facet_no_ties hu hinj ht i] with x hx
    refine (strip_limit (cutEndpoint_limit (hu i) x (hv i) hb)
      (cutEndpoint_limit (hu i) x (hv i) hc) (D := D) ?_
      (f := fun r => otherFlag (u i) (v r) (a r) i x) (freeze_otherFlag i x hx hv ha)).congr' ?_
    · simpa only [cutEndpoint_sub] using hw
    · filter_upwards [he] with r hr
      unfold F
      rw [cutFiber_sub (a r) i x (b r) (c r) hr]
  have hl := tendsto_integral_filter_of_dominated_convergence (F := F) (f := G)
    (fun _ => gaussianPDFReal 0 1 0 * (|D| + 1)) (Eventually.of_forall fun r => (hi r).aestronglyMeasurable)
    hbound (integrable_const _) hlim
  have hG : (∫ x, G x ∂stdGaussian E) = D * (gaussianPDFReal 0 1 t * facetSection u t i t) := by
    unfold G
    rw [integral_const_mul, integral_const_mul, otherFlag_integral]
  rw [hG] at hl
  refine hl.congr' (Eventually.of_forall fun r => ?_)
  unfold F
  rw [integral_div, integral_sub (cutFiber_integral (hu i) (v r) _).2
    (cutFiber_integral (hu i) (v r) _).2, (cutFiber_integral (hu i) (v r) _).1,
    (cutFiber_integral (hu i) (v r) _).1]

end GaussianOrthoplex.Count
