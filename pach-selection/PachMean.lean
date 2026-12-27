module

public import Mathlib

/-! # From directional conditioning to a single small-mean shift law

We separate from an open ball. This avoids weak compactness of the space
of laws and works directly with finite mixtures of conditional laws.
-/

@[expose] public section
namespace PachSelection

open Module Metric MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private def boundedMeans (A : Set W) (H : ℝ) : Set W :=
  {x | ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ A) ∧
    μ ≤ ENNReal.ofReal H • volume ∧ Integrable (fun z => z) μ ∧ (∫ z, z ∂μ) = x}

private theorem boundedMeans_convex (A : Set W) (H : ℝ) : Convex ℝ (boundedMeans A H) := by
  rintro _ ⟨μ, hμ, hμA, hμH, hμi, rfl⟩ _ ⟨ν, hν, hνA, hνH, hνi, rfl⟩ a b ha hb hab
  let r := ENNReal.ofReal a
  let s := ENNReal.ofReal b
  have hrs : r + s = 1 := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hi := hμi.smul_measure (c := r) ENNReal.ofReal_ne_top
  have hj := hνi.smul_measure (c := s) ENNReal.ofReal_ne_top
  refine ⟨r • μ + s • ν, ⟨?_⟩, ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure hμA _, Measure.ae_smul_measure hνA _⟩, ?_,
    integrable_add_measure.mpr ⟨hi, hj⟩, ?_⟩
  · rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hrs]
  · intro U
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine (add_le_add (mul_le_mul_right (hμH U) r) (mul_le_mul_right (hνH U) s)).trans ?_
    rw [← add_mul, hrs, one_mul]
  · rw [integral_add_measure hi hj, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private theorem conditional_mean {S A : Set W} {H : ℝ} (hc : IsCompact S) (hs : S ⊆ A)
    (hvol : 1 ≤ H * volume.real S) :
    ∃ μ : Measure W, (∫ z, z ∂μ) ∈ boundedMeans A H ∧ IsProbabilityMeasure μ ∧
      Integrable (fun z => z) μ ∧ ∀ᵐ z ∂μ, z ∈ S := by
  have hv : 0 < volume.real S := by
    rcases measureReal_nonneg (μ := volume) (s := S) |>.eq_or_lt with h | h
    · rw [← h, mul_zero] at hvol
      exact (zero_lt_one.not_ge hvol).elim
    · exact h
  let r := ENNReal.ofReal (volume.real S)⁻¹
  let μ := r • volume.restrict S
  have hne : volume S ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hv
  have hp : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    unfold μ r
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.ofReal_inv_of_pos hv, measureReal_def,
      ENNReal.ofReal_toReal hc.measure_lt_top.ne, ENNReal.inv_mul_cancel hne hc.measure_lt_top.ne]
  have hi : Integrable (fun z => z) μ :=
    (show IntegrableOn (fun z : W => z) S volume from
      continuous_id.continuousOn.integrableOn_compact hc).smul_measure ENNReal.ofReal_ne_top
  have hm : ∀ᵐ z ∂μ, z ∈ S := Measure.ae_smul_measure (ae_restrict_mem hc.measurableSet) _
  refine ⟨μ, ⟨μ, hp, hm.mono (fun _ hx => hs hx), ?_, hi, rfl⟩, hp, hi, hm⟩
  have hr : r ≤ ENNReal.ofReal H := ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hv).mpr hvol)
  intro U
  exact (mul_le_mul_left hr (volume.restrict S U)).trans
    (mul_le_mul_right (Measure.restrict_le_self U) _)

/-- If every unit-direction cut of half-width `t/2` has volume at least
    `1/H`, one mixture of the cut laws has mean of norm at most `t`. -/
theorem small_mean_mixture (A : Set W) {H t : ℝ} (ht : 0 < t)
    (h : ∀ u : W, ‖u‖ ≤ 1 → ∃ S : Set W, IsCompact S ∧ S ⊆ A ∧
      (∀ z ∈ S, inner ℝ u z ≤ t / 2) ∧ 1 ≤ H * volume.real S) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ A) ∧ ‖∫ z, z ∂μ‖ ≤ t ∧
      μ ≤ ENNReal.ofReal H • volume := by
  suffices ¬ Disjoint (ball (0 : W) t) (boundedMeans A H) by
    obtain ⟨_, hx, μ, hp, hA, hH, _, rfl⟩ := Set.not_disjoint_iff.mp this
    exact ⟨μ, hp, hA, (mem_ball_zero_iff.mp hx).le, hH⟩
  intro hd
  obtain ⟨f, r, hball, hmeans⟩ := geometric_hahn_banach_open (convex_ball _ _) isOpen_ball
    (boundedMeans_convex _ _) hd
  let v := (InnerProductSpace.toDual ℝ W).symm f
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [u, hv]
    · exact (norm_smul_inv_norm hv).le
  obtain ⟨S, hc, hs, hcut, hvol⟩ := h u hu
  obtain ⟨μ, hm, hp, hi, hS⟩ := conditional_mean hc hs hvol
  have hin : (t / 2) • u ∈ ball (0 : W) t := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos ht)]
    exact (mul_le_of_le_one_right (half_pos ht).le hu).trans_lt (half_lt_self ht)
  have he (x : W) : f x = inner ℝ v x := (InnerProductSpace.toDual_symm_apply).symm
  have hpoint (z : W) (hz : z ∈ S) : f z ≤ f ((t / 2) • u) := by
    rw [he, he, real_inner_smul_right]
    by_cases hv : v = 0
    · simp [hv]
    have cut := hcut z hz
    unfold u at cut ⊢
    rw [real_inner_smul_left, inv_mul_le_iff₀ (norm_pos_iff.mpr hv)] at cut
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀
      (norm_ne_zero_iff.mpr hv), mul_comm]
    exact cut
  have hle : f (∫ z, z ∂μ) ≤ f ((t / 2) • u) := by
    rw [← f.integral_comp_comm hi]
    exact (integral_mono_ae (f.integrable_comp hi) (integrable_const _)
      (hS.mono hpoint)).trans (by simp)
  exact (hball _ hin).not_ge ((hmeans _ hm).trans hle)

end PachSelection
