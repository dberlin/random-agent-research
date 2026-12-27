module

public import PachBrunn

/-! # Tangent estimate for the density of a centered convolution

Instead of integrating the logarithm of a possibly vanishing density,
use a supporting functional for its volume radius, then Bernoulli.
-/

@[expose] public section
namespace PachSelection

open Module Metric MeasureTheory Real Filter Topology Set
open scoped Pointwise InnerProductSpace

variable {W D : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- An affine majorant of the volume radius at the origin. The positivity
    domain need not be open and no continuity on its boundary is needed. -/
private theorem radius_support (S : D → Set W) (hd : 0 < finrank ℝ W)
    (hc : ∀ y, IsCompact (S y)) (hf : ∀ y, Convex ℝ (S y))
    (hn : ∀ᶠ y in 𝓝 (0 : D), 0 < volume.real (S y))
    (hsub : ∀ x y, ∀ z ∈ S x, ∀ w ∈ S y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • z + b • w ∈ S (a • x + b • y)) :
    ∃ L : D →L[ℝ] ℝ, ∀ y, 0 < volume.real (S y) →
      L y ≤ 1 - sectionRadius (S y) / sectionRadius (S 0) := by
  let C : Set (D × ℝ) := {p | 0 < volume.real (S p.1) ∧ p.2 ≤ sectionRadius (S p.1)}
  have hconv : Convex ℝ C := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩ ⟨y, s⟩ ⟨hy, hs⟩ a b ha hb hab
    have h := sectionRadius_concave hd (hc x) (hc y) (hf x) (hf y) hx hy (hc (a • x + b • y))
      ha hb hab (fun z hz w hw => hsub x y z hz w hw a b ha hb hab)
    exact ⟨h.1, (add_le_add (mul_le_mul_of_nonneg_left hr ha)
      (mul_le_mul_of_nonneg_left hs hb)).trans h.2⟩
  let c := sectionRadius (S 0)
  have hc₀ : 0 < c := sectionRadius_pos _
  have hbottom : ((0 : D), (-1 : ℝ)) ∈ interior C := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt (x := ((0 : D), (-1 : ℝ))) hn,
      continuous_snd.continuousAt (x := ((0 : D), (-1 : ℝ)))
        (Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with p hp ht
    exact ⟨hp, (show p.2 < 0 from ht).le.trans (sectionRadius_pos _).le⟩
  have htop : ((0 : D), c) ∉ interior C := by
    intro h
    have hm : ∀ᶠ t : ℝ in 𝓝[>] c, ((0 : D), t) ∈ C :=
      ((continuous_const.prodMk continuous_id).continuousWithinAt (x := c) (s := Ioi c))
        (mem_interior_iff_mem_nhds.mp h)
    obtain ⟨t, ht, ht'⟩ := (hm.and self_mem_nhdsWithin).exists
    exact (show c < t from ht').not_ge ht.2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior htop
  have hle : C ⊆ {p | f p ≤ f (0, c)} := by
    refine subset_closure.trans ?_
    rw [← hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hbottom⟩]
    exact closure_minimal (fun p hp => (hsep p hp).le) (isClosed_le f.continuous continuous_const)
  let L := f.comp (ContinuousLinearMap.inl ℝ D ℝ)
  let k := f (0, 1)
  have he (y : D) (r : ℝ) : f (y, r) = L y + r * k := by
    rw [show (y, r) = (y, (0:ℝ)) + r • ((0 : D), (1:ℝ)) by simp, map_add, map_smul]
    rfl
  have hk : 0 < k := by
    have h := hsep _ hbottom
    rw [he, he] at h
    by_contra! hh
    exact h.not_ge (add_le_add_right (mul_le_mul_of_nonpos_right (by linarith only [hc₀]) hh) _)
  refine ⟨(c * k)⁻¹ • L, fun y hy => ?_⟩
  have h : f (y, sectionRadius (S y)) ≤ f (0, c) := hle ⟨hy, le_rfl⟩
  rw [he, he, map_zero, zero_add] at h
  change (c * k)⁻¹ * L y ≤ 1 - sectionRadius (S y) / c
  rw [inv_mul_le_iff₀ (mul_pos hc₀ hk)]
  field_simp
  linarith only [h]

private theorem tangent_power {r c x : ℝ} (hr : 0 < r) (hc : 0 < c) (n : ℕ)
    (hx : x ≤ 1 - r / c) : (1 + n * x) * r ^ n ≤ c ^ n := by
  have h : 1 - r / c ≤ c / r - 1 := by
    field_simp
    nlinarith only [sq_nonneg (c - r)]
  have h' := one_add_mul_le_pow (show -2 ≤ c / r - 1 by linarith only [div_pos hc hr]) n
  rw [add_sub_cancel, div_pow] at h'
  exact (le_div_iff₀ (pow_pos hr _)).mp
    ((add_le_add_right (mul_le_mul_of_nonneg_left (hx.trans h) (Nat.cast_nonneg n)) 1).trans h')

/-- Signed affine test function whose section integral is maximized at
    zero, and whose integral on centered distributions is simply the mass. -/
theorem section_support (S : D → Set W) (hd : 0 < finrank ℝ W)
    (hc : ∀ y, IsCompact (S y)) (hf : ∀ y, Convex ℝ (S y))
    (hn : ∀ᶠ y in 𝓝 (0 : D), 0 < volume.real (S y))
    (hsub : ∀ x y, ∀ z ∈ S x, ∀ w ∈ S y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • z + b • w ∈ S (a • x + b • y)) :
    ∃ L : D →L[ℝ] ℝ, ∀ y, (1 + L y) * volume.real (S y) ≤ volume.real (S 0) := by
  obtain ⟨L, hL⟩ := radius_support S hd hc hf hn hsub
  refine ⟨(finrank ℝ W : ℝ) • L, fun y => ?_⟩
  rcases (measureReal_nonneg (μ := volume) (s := S y)).eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact measureReal_nonneg
  rw [← sectionRadius_volume hd hp, ← sectionRadius_volume hd hn.self_of_nhds, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tangent_power (sectionRadius_pos _) (sectionRadius_pos _) _
    (hL y hp)) (ballKappa_pos hd).le

/-- Sections of the joint convolution constraints. -/
def shiftSection (Q : Set W) (A : Set D) (B : W →ₗ[ℝ] D) (y : D) : Set W :=
  {z | z ∈ Q ∧ y - B z ∈ A}

omit [MeasurableSpace W] [BorelSpace W] in
theorem shiftSection_compact {Q : Set W} {A : Set D} (B : W →ₗ[ℝ] D)
    (hQ : IsCompact Q) (hA : IsCompact A) (y : D) : IsCompact (shiftSection Q A B y) :=
  hQ.inter_right (hA.isClosed.preimage (continuous_const.sub B.continuous_of_finiteDimensional))

theorem shiftSection_support {Q : Set W} {A : Set D} (B : W →ₗ[ℝ] D)
    (hd : 0 < finrank ℝ W) (hQ : IsCompact Q) (hcQ : Convex ℝ Q) (h0Q : 0 ∈ interior Q)
    (hA : IsCompact A) (hcA : Convex ℝ A) (h0A : 0 ∈ interior A) :
    ∃ L : D →L[ℝ] ℝ, ∀ y, (1 + L y) * volume.real (shiftSection Q A B y) ≤
      volume.real (shiftSection Q A B 0) := by
  have hsub (x y : D) (z) (hz : z ∈ shiftSection Q A B x) (w) (hw : w ∈ shiftSection Q A B y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • z + b • w ∈ shiftSection Q A B (a • x + b • y) := by
    refine ⟨hcQ hz.1 hw.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact hcA hz.2 hw.2 ha hb hab
  refine section_support _ hd (shiftSection_compact B hQ hA) ?_ ?_ hsub
  · intro y z hz w hw a b ha hb hab
    have h := hsub y y z hz w hw a b ha hb hab
    rwa [← add_smul, hab, one_smul] at h
  · filter_upwards [isOpen_interior.mem_nhds h0A] with y hy
    have hm : (0 : W) ∈ interior (shiftSection Q A B y) := by
      apply mem_interior_iff_mem_nhds.mpr
      have h : Continuous (fun z => y - B z) := continuous_const.sub B.continuous_of_finiteDimensional
      exact inter_mem (mem_interior_iff_mem_nhds.mp h0Q)
        (h.continuousAt (mem_interior_iff_mem_nhds.mp (by simpa using hy)))
    exact ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0, hm⟩).ne'
      (shiftSection_compact B hQ hA y).measure_lt_top.ne

end PachSelection
