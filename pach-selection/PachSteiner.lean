module

public import Mathlib

/-! # Simultaneous Steiner symmetrization

Write membership as two endpoints separated by the reflected chord. This
formulation works with degenerate fibers and with points in the mirror. -/

@[expose] public section
namespace PachSelection

open Submodule Module Metric Filter Topology Set MeasureTheory Real
open scoped Pointwise InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Submodule ℝ V} {K L : Set V} {x : V}

def steiner (W : Submodule ℝ V) (K : Set V) : Set V :=
  {x | ∃ v ∈ W, x + v ∈ K ∧ Wᗮ.reflection x + v ∈ K}

theorem steiner_mono (W : Submodule ℝ V) (h : K ⊆ L) : steiner W K ⊆ steiner W L := by
  rintro _ ⟨v, hv, hy, hz⟩
  exact ⟨v, hv, h hy, h hz⟩

theorem steiner_ball (W : Submodule ℝ V) {r : ℝ} (h : closedBall 0 r ⊆ K) :
    closedBall 0 r ⊆ steiner W K := by
  intro x hx
  refine ⟨0, W.zero_mem, by simpa using h hx, ?_⟩
  apply h
  simpa only [add_zero, mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

theorem steiner_convex (W : Submodule ℝ V) (h : Convex ℝ K) : Convex ℝ (steiner W K) := by
  rintro x ⟨v, hv, hx, hx'⟩ y ⟨w, hw, hy, hy'⟩ a b ha hb hab
  refine ⟨a • v + b • w, W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hw), ?_, ?_⟩
  · simpa only [smul_add, add_add_add_comm (a • x) (a • v)] using h hx hy ha hb hab
  · rw [map_add, map_smul, map_smul]
    simpa only [smul_add, add_add_add_comm (a • Wᗮ.reflection x) (a • v)] using h hx' hy' ha hb hab

theorem sub_reflection_mem (W : Submodule ℝ V) (x : V) : x - Wᗮ.reflection x ∈ W := by
  rw [reflection_orthogonal_apply, Submodule.reflection_apply, sub_neg_eq_add,
    show x + (2 • W.starProjection x - x) = 2 • W.starProjection x by abel]
  rw [two_smul]
  exact W.add_mem (W.starProjection_apply_mem x) (W.starProjection_apply_mem x)

/-- Compactness follows from the image of the pairs on each common fiber. -/
theorem steiner_compact (W : Submodule ℝ V) (h : IsCompact K) : IsCompact (steiner W K) := by
  let T := (K ×ˢ K) ∩ {z : V × V | z.1 - z.2 ∈ W}
  let f := fun z : V × V => (1 / 2 : ℝ) • (z.1 + Wᗮ.reflection z.2)
  have ht : IsCompact T := (h.prod h).inter_right
    (W.isClosed_of_finiteDimensional.preimage (continuous_fst.sub continuous_snd))
  have he : steiner W K = f '' T := by
    ext x
    constructor
    · rintro ⟨v, hv, hx, hy⟩
      refine ⟨(x + v, Wᗮ.reflection x + v), ⟨⟨hx, hy⟩, ?_⟩, ?_⟩
      · change x + v - (Wᗮ.reflection x + v) ∈ W
        rw [add_sub_add_right_eq_sub]
        exact sub_reflection_mem W x
      · simp only [f, map_add, reflection_reflection,
          reflection_mem_subspace_orthogonal_precomplement_eq_neg hv]
        module
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      change a - b ∈ W at hab
      have ht' : a - Wᗮ.reflection b ∈ W := by
        simpa only [sub_add_sub_cancel] using W.add_mem hab (sub_reflection_mem W b)
      let v := (1 / 2 : ℝ) • (a - Wᗮ.reflection b)
      have hm : v ∈ W := W.smul_mem _ ht'
      have hv : f (a,b) + v = a := by unfold f v; dsimp; module
      have hz : f (a,b) - v = Wᗮ.reflection b := by unfold f v; dsimp; module
      refine ⟨v, hm, hv.symm ▸ ha, ?_⟩
      have he' := congrArg Wᗮ.reflection hz
      rw [map_sub, reflection_mem_subspace_orthogonal_precomplement_eq_neg hm,
        sub_neg_eq_add, reflection_reflection] at he'
      rwa [he']
  rw [he]
  exact ht.image (by unfold f; fun_prop)

private theorem steiner_interior_of_pair (W : Submodule ℝ V) {v : V} (hv : v ∈ W)
    (hx : x + v ∈ interior K) (hy : Wᗮ.reflection x + v ∈ interior K) :
    x ∈ interior (steiner W K) := by
  rw [mem_interior_iff_mem_nhds]
  have h₁ : Continuous (fun z : V => z + v) := by fun_prop
  have h₂ : Continuous (fun z : V => Wᗮ.reflection z + v) := by fun_prop
  filter_upwards [h₁.continuousAt (mem_interior_iff_mem_nhds.mp hx),
    h₂.continuousAt (mem_interior_iff_mem_nhds.mp hy)] with z hz hz'
  exact ⟨v, hv, hz, hz'⟩

/-- If one endpoint is interior then both ends of the centered chord are
    interior. In the tangent case the displacement is simply zero. -/
theorem steiner_interior (W : Submodule ℝ V) (hc : Convex ℝ K)
    (hx : x ∈ interior K) (hy : Wᗮ.reflection x ∈ K) :
    x ∈ interior (steiner W K) ∧ Wᗮ.reflection x ∈ interior (steiner W K) := by
  let y := Wᗮ.reflection x
  have h : Continuous (fun t : ℝ => x + t • (x-y)) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (x-y) ∈ interior K := by
    have h₀ : x + (0 : ℝ) • (x-y) ∈ interior K := by simpa using hx
    exact (h.continuousAt.continuousWithinAt (isOpen_interior.mem_nhds h₀))
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨t, hx', ht, ht'⟩ := (he.and hh).exists
  have hv := W.smul_mem t (sub_reflection_mem W x)
  have hy' : y + t • (x-y) ∈ interior K := by
    refine hc.openSegment_interior_self_subset_interior hx hy ⟨t, 1-t, ht,
      sub_pos.mpr ht', by ring, ?_⟩
    change t • x + (1-t) • y = _
    module
  exact ⟨steiner_interior_of_pair W hv hx' hy',
    steiner_interior_of_pair W hv hy' (by rw [reflection_reflection]; exact hx')⟩

/-- A compact convex section of a line has a center of symmetry. -/
theorem center_of_line_section (hW : finrank ℝ W = 1) {F : Set W}
    (hc : IsCompact F) (hf : Convex ℝ F) :
    ∃ c : W, ∀ z : W, c + z ∈ F ↔ c - z ∈ F := by
  by_cases h : F.Nonempty
  · let e : W ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq W ℝ (by rw [hW, finrank_self])
    have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
    obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn h he.continuousOn
    obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn h he.continuousOn
    have hmem (u : W) : u ∈ F ↔ e a ≤ e u ∧ e u ≤ e b := by
      refine ⟨fun hu => ⟨hmin hu, hmax hu⟩, fun hu => ?_⟩
      have hi : e u ∈ e '' F := (hf.linear_image e.toLinearMap).ordConnected.out
        (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hu
      exact e.injective.mem_set_image.mp hi
    refine ⟨(1 / 2 : ℝ) • (a + b), fun z => ?_⟩
    rw [hmem, hmem, map_sub, map_add, map_smul, map_add, smul_eq_mul]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  · exact ⟨0, by simp [not_nonempty_iff_eq_empty.mp h]⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem steiner_section (W : Submodule ℝ V) (hW : finrank ℝ W = 1)
    (hc : IsCompact K) (hf : Convex ℝ K) (y : Wᗮ) :
    volume {z : W | (z : V) + (y : V) ∈ steiner W K} =
      volume {z : W | (z : V) + (y : V) ∈ K} := by
  let F := {z : W | (z : V) + (y : V) ∈ K}
  have hF : IsCompact F := ((Homeomorph.addRight (y : V)).isClosedEmbedding.comp
    (W.isClosedEmbedding_subtype W.isClosed_of_finiteDimensional)).isCompact_preimage hc
  have hconv : Convex ℝ F := by
    intro z hz w hw a b ha hb hab
    have h := hf (show (z : V) + (y : V) ∈ K from hz) hw ha hb hab
    change ((↑(a • z + b • w) : V) + (y : V)) ∈ K
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
    exact h
  obtain ⟨c, hsym⟩ := center_of_line_section hW hF hconv
  have hrev (u : W) (hu : u ∈ F) : c + c - u ∈ F := by
    have h := (hsym (u - c)).mp (by simpa [add_comm] using hu)
    rwa [show c - (u - c) = c + c - u by abel] at h
  have he : {z : W | (z : V) + (y : V) ∈ steiner W K} = (fun z => c + z) ⁻¹' F := by
    ext z
    have hr : Wᗮ.reflection ((z : V) + (y : V)) = -(z : V) + (y : V) := by
      rw [map_add, reflection_mem_subspace_orthogonal_precomplement_eq_neg z.property,
        reflection_mem_subspace_eq_self y.property]
    change (∃ v ∈ W, (z : V) + (y : V) + v ∈ K ∧
      Wᗮ.reflection ((z : V) + (y : V)) + v ∈ K) ↔ c + z ∈ F
    rw [hr]
    have h₁ (v : W) : (z : V) + (y : V) + (v : V) ∈ K ↔ v + z ∈ F := by
      change _ ↔ ((↑(v + z) : V) + (y : V)) ∈ K
      rw [Submodule.coe_add, add_comm _ (v : V), ← add_assoc]
    have h₂ (v : W) : -(z : V) + (y : V) + (v : V) ∈ K ↔ v - z ∈ F := by
      change _ ↔ ((↑(v - z) : V) + (y : V)) ∈ K
      rw [Submodule.coe_sub, sub_eq_add_neg, add_comm _ (v : V), ← add_assoc]
    constructor
    · rintro ⟨v, hv, hv₁, hv₂⟩
      let u : W := ⟨v, hv⟩
      have h := hconv ((h₁ u).mp hv₁) (hrev _ ((h₂ u).mp hv₂))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      rwa [show (1 / 2 : ℝ) • (u + z) + (1 / 2 : ℝ) • (c + c - (u - z)) = c + z by module] at h
    · intro hz
      exact ⟨c, c.property, (h₁ c).mpr hz, (h₂ c).mpr ((hsym z).mp hz)⟩
  rw [he, measure_preimage_add]

/-- Fubini in the orthogonal decomposition. All sections are measured in
    their own Euclidean spaces; there is no choice of a measurable center. -/
theorem steiner_volume (W : Submodule ℝ V) (hW : finrank ℝ W = 1)
    (hc : IsCompact K) (hf : Convex ℝ K) : volume (steiner W K) = volume K := by
  have split (D : Set V) (hD : IsCompact D) :
      volume D = ∫⁻ y : Wᗮ, volume {z : W | (z : V) + (y : V) ∈ D} := by
    have hp := W.orthogonalDecomposition.symm.measurePreserving.comp
      (WithLp.volume_preserving_toLp W Wᗮ)
    rw [← hp.measure_preimage hD.measurableSet.nullMeasurableSet, Measure.volume_eq_prod W Wᗮ,
      Measure.prod_apply_symm (hp.measurable hD.measurableSet)]
    rfl
  rw [split _ (steiner_compact W hc), split _ hc]
  exact lintegral_congr fun y => steiner_section W hW hc hf y

end PachSelection
