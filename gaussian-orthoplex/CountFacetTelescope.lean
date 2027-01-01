module

public import CountFacetVariation

@[expose] public section
open ProbabilityTheory Filter Topology

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem offset_variation {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) {v : ℝ → I → E} {a b : ℝ → I → ℝ} {D : I → ℝ}
    (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)))
    (ha : ∀ j, Tendsto (fun r => a r j) (𝓝 0) (𝓝 t))
    (hb : ∀ j, Tendsto (fun r => b r j) (𝓝 0) (𝓝 t))
    (hD : ∀ j, Tendsto (fun r => (b r j - a r j) / r) (𝓝[≠] 0) (𝓝 (D j))) :
    Tendsto (fun r => (offsetMass (v r) (b r) - offsetMass (v r) (a r)) / r)
      (𝓝[≠] 0) (𝓝 (∑ i, D i * (gaussianPDFReal 0 1 t * facetSection u t i t))) := by
  let c (s : Finset I) (r : ℝ) (j : I) := if j ∈ s then b r j else a r j
  have hc (s : Finset I) (j : I) : Tendsto (fun r => c s r j) (𝓝 0) (𝓝 t) := by
    by_cases hj : j ∈ s
    · simpa only [c, ite_eq_left hj] using hb j
    · simpa only [c, ite_eq_right hj] using ha j
  have h (s : Finset I) : Tendsto (fun r => (offsetMass (v r) (c s r) - offsetMass (v r) (a r)) / r)
      (𝓝[≠] 0) (𝓝 (∑ i ∈ s, D i * (gaussianPDFReal 0 1 t * facetSection u t i t))) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz (r : ℝ) : c ∅ r = a r := by funext j; simp [c]
      simp only [hz, sub_self, zero_div, Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      have h₁ (r : ℝ) : Function.update (c s r) i (b r i) = c (insert i s) r := by
        funext j
        by_cases hj : j = i
        · subst j; simp [c]
        · simp [c, hj]
      have h₂ (r : ℝ) : Function.update (c s r) i (a r i) = c s r := by
        funext j
        by_cases hj : j = i
        · subst j; simp [c, hi]
        · rw [Function.update_of_ne hj]
      rw [Finset.sum_insert hi]
      refine ((offset_single_variation hu hinj ht i hv (hc s) (ha i) (hb i) (hD i)).add ih).congr'
        (Eventually.of_forall fun r => ?_)
      rw [h₁, h₂]
      ring
  have he (r : ℝ) : c Finset.univ r = b r := by funext j; simp [c]
  simpa only [he] using h Finset.univ

theorem polyMass_hasDerivAt {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (polyMass u) (∑ i, gaussianPDFReal 0 1 t * facetSection u t i t) t := by
  have h := offset_variation hu hinj ht (v := fun _ => u) (a := fun _ _ => t)
    (b := fun r _ => t + r) (D := fun _ => 1) (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) (fun _ => by
      simpa only [add_zero] using (show Continuous (fun r : ℝ => t + r) by fun_prop).tendsto 0)
    (fun _ => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [add_sub_cancel_left, div_self (show r ≠ 0 from hr)])
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [offsetMass, polyMass, one_mul, smul_eq_mul, div_eq_inv_mul] using h

end GaussianOrthoplex.Count
