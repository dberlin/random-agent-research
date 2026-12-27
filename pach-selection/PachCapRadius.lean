module

public import PachNarrowDimension

/-! The enlarged radius and an arbitrarily thin full-dimensional neighborhood.
The cost is controlled even for lower-dimensional original hulls. -/

@[expose] public section
namespace PachSelection

open MeasureTheory Metric Real Module
open scoped Pointwise

variable {d : ℕ} {x : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem cap_radius (hd : 0 < d) {K : Set E} (hc : IsCompact K) (hz : 0 ∈ K)
    (hu : ∀ u ∈ K, ‖u‖ ≤ 1) (x : ℝ) :
    exp (-x) ≤ enlargedRadius K x ∧ enlargedRadius K x ≤ 1 + exp (-x) ∧
      volume.real (K + closedBall 0 (exp (-x))) =
        enlargedRadius K x ^ d * volume.real (closedBall (0 : E) 1) := by
  let D := K + closedBall 0 (exp (-x))
  have hK := ballKappa_pos hd
  have hr := enlargedRadius_pos hd hc ⟨0, hz⟩ x
  have hv : volume.real D = ballKappa d * enlargedRadius K x ^ d := by
    rw [enlargedRadius, one_div, Real.rpow_inv_natCast_pow
      (div_nonneg measureReal_nonneg hK.le) hd.ne', mul_div_cancel₀ _ hK.ne']
  have hlo : closedBall (0 : E) (exp (-x)) ⊆ D := fun z h => ⟨0, hz, z, h, zero_add _⟩
  have hhi : D ⊆ closedBall (0 : E) (1 + exp (-x)) := by
    rintro _ ⟨y, hy, z, hz', rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz' ⊢
    exact (norm_add_le _ _).trans (add_le_add (hu y hy) hz')
  have hlo' := measureReal_mono (μ := volume) hlo (hc.add (isCompact_closedBall _ _)).measure_lt_top.ne
  have hhi' := measureReal_mono (μ := volume) hhi measure_closedBall_lt_top.ne
  rw [volume_real_closedBall_eq_kappa _ (exp_pos _).le, finrank_euclideanSpace_fin, hv] at hlo'
  rw [volume_real_closedBall_eq_kappa _ (by positivity), finrank_euclideanSpace_fin, hv] at hhi'
  refine ⟨le_of_pow_le_pow_left₀ hd.ne' hr.le ((mul_le_mul_iff_right₀ hK).mp hlo'),
    le_of_pow_le_pow_left₀ hd.ne' (by positivity) ((mul_le_mul_iff_right₀ hK).mp hhi'), ?_⟩
  rw [volume_real_closedBall_eq_kappa _ zero_le_one, finrank_euclideanSpace_fin, one_pow, mul_one,
    mul_comm]
  exact hv

/-- For any continuous row cost bounded strictly on the rescaled hull, there
is a positive thickening staying under the bound and within the volume budget. -/
theorem cap_neighborhood {K : Set E} (hc : IsCompact K) (hf : Convex ℝ K)
    (hz : 0 ∈ K) (hsym : -K = K) {r δ b : ℝ} (hr : 0 < r) (hδ : 0 < δ) {f : E → ℝ}
    (hcont : Continuous f) (hb : ∀ u ∈ K, f (r⁻¹ • u) < b) :
    ∃ A : Set E, IsCompact A ∧ Convex ℝ A ∧ (0 : E) ∈ interior A ∧
      (∀ u ∈ A, -u ∈ A) ∧ (∀ u ∈ K, r⁻¹ • u ∈ A) ∧ r • A ⊆ K + closedBall 0 (δ / 2) ∧
      ∀ z ∈ A, f z ≤ b := by
  let S := r⁻¹ • K
  have hs : IsCompact S := hc.smul _
  have hs0 : (0 : E) ∈ S := ⟨0, hz, smul_zero _⟩
  have hsub : S ⊆ {u | f u < b} := by
    rintro _ ⟨u, hu, rfl⟩
    exact hb u hu
  obtain ⟨η, hη, heta⟩ := hs.exists_cthickening_subset_open (isOpen_lt hcont continuous_const) hsub
  let ε := min η (δ / 2 / r)
  have he : 0 < ε := lt_min hη (by positivity)
  refine ⟨S + closedBall 0 ε, hs.add (isCompact_closedBall _ _),
    (hf.smul _).add (convex_closedBall _ _), ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds _ he) ?_)
    exact fun z hz' => ⟨0, hs0, z, hz', zero_add _⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, z, hz', rfl⟩
    have hnu : -u ∈ K := Set.mem_neg.mp (show u ∈ -K by rwa [hsym])
    have hnz : -z ∈ closedBall 0 ε := by simpa [mem_closedBall] using hz'
    refine ⟨_, ⟨-u, hnu, rfl⟩, -z, hnz, ?_⟩
    change r⁻¹ • (-u) + -z = -(r⁻¹ • u + z)
    rw [smul_neg, neg_add]
  · intro u hu
    exact ⟨_, ⟨u, hu, rfl⟩, 0, mem_closedBall_self he.le, add_zero _⟩
  · rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, z, hz', rfl⟩, rfl⟩
    change r • (r⁻¹ • u + z) ∈ K + closedBall 0 (δ / 2)
    rw [smul_add, smul_inv_smul₀ hr.ne']
    refine ⟨u, hu, r • z, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz' ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact (le_div_iff₀ hr).mp (hz'.trans (min_le_right _ _))
  · rintro _ ⟨u, hu, z, hz', rfl⟩
    have h : u + z ∈ closedBall u η := by
      rw [mem_closedBall, dist_zero_right] at hz'
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hz'.trans (min_le_left _ _)
    exact le_of_lt (heta (closedBall_subset_cthickening hu η h))

end PachSelection
end
