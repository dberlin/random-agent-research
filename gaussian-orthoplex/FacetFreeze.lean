module

public import FacetCut
public import FacetStrip

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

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

theorem cutEndpoint_limit {p : E} (hp : ‖p‖ = 1) (x : E) {t : ℝ}
    {w : ℝ → E} {a : ℝ → ℝ} (hw : Tendsto w (𝓝 0) (𝓝 p)) (ha : Tendsto a (𝓝 0) (𝓝 t)) :
    Tendsto (fun r => cutEndpoint p (w r) x (a r)) (𝓝[≠] 0) (𝓝 t) := by
  have hc : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hd : Tendsto (fun r => ⟪w r, p⟫) (𝓝 0) (𝓝 (1 : ℝ)) := by
    rw [← hc]
    exact hw.inner tendsto_const_nhds
  have hy := hw.sub (hd.smul (tendsto_const_nhds (x := p)))
  have hz := (ha.sub (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x)))).div hd one_ne_zero
  rw [one_smul, sub_self, inner_zero_left, sub_zero, div_one] at hz
  exact hz.mono_left nhdsWithin_le_nhds

theorem cutWidth_limit {p : E} (hp : ‖p‖ = 1) {D : ℝ} {w : ℝ → E} {b c : ℝ → ℝ}
    (hw : Tendsto w (𝓝 0) (𝓝 p))
    (hD : Tendsto (fun r => (c r - b r) / r) (𝓝[≠] 0) (𝓝 D)) :
    Tendsto (fun r => ((c r - b r) / ⟪w r, p⟫) / r) (𝓝[≠] 0) (𝓝 D) := by
  have hd : Tendsto (fun r => ⟪w r, p⟫) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
    simpa only [real_inner_self_eq_norm_sq, hp, one_pow] using
      (hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := p))).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h := hD.div hd one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun r => div_right_comm _ _ _)

theorem cutEndpoint_sub (p w x : E) (b c : ℝ) :
    cutEndpoint p w x c - cutEndpoint p w x b = (c - b) / ⟪w, p⟫ := by
  unfold cutEndpoint
  rw [← sub_div, sub_sub_sub_cancel_right]

end GaussianOrthoplex
