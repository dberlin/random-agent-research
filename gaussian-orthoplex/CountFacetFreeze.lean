module

public import CountFacetCut
public import FacetFreeze

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem otherFlag_integral (u : I → E) (t : ℝ) (i : I) :
    (∫ x, otherFlag (u i) u (fun _ => t) i x t ∂stdGaussian E) = facetSection u t i t := by
  have h := (measurable_others u (fun _ => t) i).preimage
    (show Measurable (fun x => slicePoint (u i) x t) by unfold slicePoint; fun_prop)
  rw [← show (stdGaussian E).real ((fun x => slicePoint (u i) x t) ⁻¹'
    {y | ∀ j, j ≠ i → ⟪u j, y⟫ ≤ t}) = facetSection u t i t from rfl,
    ← integral_indicator_one h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [otherFlag, Set.indicator]

theorem freeze_otherFlag {u : I → E} {t : ℝ} (i : I) (x : E)
    (hx : ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≠ t)
    {v : ℝ → I → E} {a : ℝ → I → ℝ}
    (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)))
    (ha : ∀ j, Tendsto (fun r => a r j) (𝓝 0) (𝓝 t)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), otherFlag (u i) (v z.1) (a z.1) i x z.2 =
      otherFlag (u i) u (fun _ => t) i x t := by
  have hh : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), ∀ j, j ≠ i →
      (⟪v z.1 j, slicePoint (u i) x z.2⟫ ≤ a z.1 j ↔ ⟪u j, slicePoint (u i) x t⟫ ≤ t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun hji => ?_
    have hc : Continuous (slicePoint (u i) x) := by unfold slicePoint; fun_prop
    have hf : Tendsto Prod.fst (𝓝 ((0 : ℝ), t)) (𝓝 0) := continuous_fst.tendsto _
    have hs : Tendsto Prod.snd (𝓝 ((0 : ℝ), t)) (𝓝 t) := continuous_snd.tendsto _
    have hL : Tendsto (fun z : ℝ × ℝ => ⟪v z.1 j, slicePoint (u i) x z.2⟫)
        (𝓝 (0, t)) (𝓝 ⟪u j, slicePoint (u i) x t⟫) :=
      ((hv j).comp hf).inner ((hc.tendsto t).comp hs)
    have hR : Tendsto (fun z : ℝ × ℝ => a z.1 j) (𝓝 (0, t)) (𝓝 t) := (ha j).comp hf
    rcases lt_or_gt_of_ne (hx j hji) with h | h
    · exact (hL.eventually_lt hR h).mono fun _ hz => iff_of_true hz.le h.le
    · exact (hR.eventually_lt hL h).mono fun _ hz => iff_of_false hz.not_ge h.not_ge
  filter_upwards [hh] with z hz
  have he : (∀ j, j ≠ i → ⟪v z.1 j, slicePoint (u i) x z.2⟫ ≤ a z.1 j) ↔
      (∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≤ t) :=
    forall_congr' fun j => forall_congr' (hz j)
  simp [otherFlag, Set.indicator, he]

end GaussianOrthoplex.Count
