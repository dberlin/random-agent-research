module

public import PachSteiner

/-! # Increasing inradius by finitely many simultaneous symmetrizations

The predicate `P` may include the existence of the other colors, the radius
constraints already established on them, and a common determinant bound.
No compactness theorem for a space of convex bodies is needed. -/

@[expose] public section
namespace PachSelection

open Submodule Module Metric Filter Topology Set Real
open scoped Pointwise InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} {r R : ℝ}

/-- Once there is one interior point at the given radius, reflect its open
    patch finitely many times. Each previous patch stays interior. -/
theorem steiner_expand (P : Set V → Prop)
    (hstep : ∀ (L : Set V) (u : V), u ≠ 0 → P L → P (steiner (ℝ ∙ u) L))
    (hk : P K) (hc : Convex ℝ K) (hr : 0 < r) (hb : closedBall 0 r ⊆ K)
    (y : V) (hy : y ∈ interior K) (hy' : ‖y‖ = r) :
    ∃ (L : Set V) (s : ℝ), P L ∧ r < s ∧ closedBall 0 s ⊆ L := by
  classical
  let B := closedBall (0 : V) r
  let U := fun u : V => (ℝ ∙ u)ᗮ.reflection ⁻¹' interior K
  have cover : B ⊆ ⋃ u, U u := by
    intro x hx
    rw [mem_iUnion]
    rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with he | hl
    · refine ⟨x-y, ?_⟩
      change (ℝ ∙ (x-y))ᗮ.reflection x ∈ interior K
      rwa [Submodule.reflection_sub (he.trans hy'.symm)]
    · refine ⟨0, interior_mono hb ?_⟩
      rw [interior_closedBall _ hr.ne', mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact hl
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : V) r).elim_finite_subcover U
    (fun _ => isOpen_interior.preimage (LinearIsometryEquiv.continuous _)) cover
  have build (s : Finset V) : ∃ L, P L ∧ Convex ℝ L ∧ B ⊆ L ∧
      ∀ x ∈ B, x ∈ interior K ∨ (∃ u ∈ s, x ∈ U u) → x ∈ interior L := by
    induction s using Finset.induction_on with
    | empty => exact ⟨K, hk, hc, hb, by simp⟩
    | @insert u s _ ih =>
      obtain ⟨L, hp, hf, hb', hmem⟩ := ih
      by_cases hu : u = 0
      · subst u
        refine ⟨L, hp, hf, hb', fun x hx h => hmem x hx ?_⟩
        rcases h with h | ⟨v, hv, hv'⟩
        · exact Or.inl h
        rcases Finset.mem_insert.mp hv with rfl | hv
        · left
          exact (reflection_mem_subspace_eq_self (show x ∈ (ℝ ∙ (0 : V))ᗮ by simp)) ▸ hv'
        exact Or.inr ⟨v, hv, hv'⟩
      let W := ℝ ∙ u
      refine ⟨steiner W L, hstep L u hu hp, steiner_convex W hf, steiner_ball W hb', ?_⟩
      intro x hx h
      have hx' : Wᗮ.reflection x ∈ B := by
        simpa only [B, mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
      by_cases hxu : x ∈ U u
      · have hrx : Wᗮ.reflection x ∈ interior L := hmem _ hx' (Or.inl hxu)
        have h' := steiner_interior W hf hrx (by rw [reflection_reflection]; exact hb' hx)
        simpa only [reflection_reflection] using h'.2
      apply (steiner_interior W hf (hmem x hx ?_) (hb' hx')).1
      rcases h with h | ⟨v, hv, hv'⟩
      · exact Or.inl h
      exact Or.inr ⟨v, (Finset.mem_insert.mp hv).resolve_left (by rintro rfl; contradiction), hv'⟩
  obtain ⟨L, hp, _, _, hmem⟩ := build t
  have hsub : B ⊆ interior L := by
    intro x hx
    obtain ⟨u, hu, hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact hmem x hx (Or.inr ⟨u, hu, hx'⟩)
  obtain ⟨δ, hδ, hinc⟩ := (isCompact_closedBall (0 : V) r).exists_cthickening_subset_open
    isOpen_interior hsub
  rw [cthickening_closedBall hδ.le hr.le] at hinc
  exact ⟨L, δ+r, hp, by linarith, hinc.trans interior_subset⟩

/-- The same sequence of directions can be used on any rotated and rescaled
    copy of a test body. Inclusion suffices; the ambient body can be larger. -/
theorem steiner_similarity (u : V) (U : V ≃ₗᵢ[ℝ] V) (t : ℝ) {A L : Set V}
    (h : ∀ z ∈ A, t • U z ∈ L) :
    ∀ z ∈ steiner (ℝ ∙ u) A, t • U z ∈ steiner (ℝ ∙ U u) L := by
  rintro z ⟨v, hv, hz, hz'⟩
  have he : (ℝ ∙ U u) = (ℝ ∙ u).map (U.toLinearEquiv : V →ₗ[ℝ] V) := by
    rw [Submodule.map_span, image_singleton]; rfl
  rw [he]
  refine ⟨t • U v, Submodule.smul_mem _ _ ⟨v, hv, rfl⟩, ?_, ?_⟩
  · simpa only [map_add, smul_add] using h _ hz
  · have hr := congrArg (fun W : Submodule ℝ V => W.reflection)
      (Submodule.map_orthogonal_equiv (ℝ ∙ u) U)
    rw [← hr, reflection_map_apply, map_smul, LinearIsometryEquiv.symm_apply_apply, map_smul]
    simpa only [map_add, smul_add, map_smul] using h _ hz'

/-- For any property preserved by Steiner operations, each radius strictly
    below the guaranteed outer radius is attainable as an inner radius.
    The supremum need not be attained: work on a single model hull and lift
    each operation to all its contracted copies. -/
theorem steiner_inradius (P : Set V → Prop)
    (hstep : ∀ (L : Set V) (u : V), u ≠ 0 → P L → P (steiner (ℝ ∙ u) L))
    (hconv : ∀ L, P L → Convex ℝ L)
    (hreach : ∀ L, P L → 0 ∈ L → ∃ z ∈ L, ‖z‖ = R)
    (hk : P K) (h₀ : 0 ∈ interior K) (hr : r < R) :
    ∃ L, P L ∧ closedBall 0 r ⊆ L := by
  classical
  by_contra! hno
  let S := {a : ℝ | ∃ L, P L ∧ closedBall 0 a ⊆ L}
  have hupp : ∀ a ∈ S, a ≤ r := by
    rintro a ⟨L, hl, ha⟩
    exact le_of_not_gt fun h => hno L hl ((closedBall_subset_closedBall h.le).trans ha)
  have hbd : BddAbove S := ⟨r, hupp⟩
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h₀)
  have hδ' : δ / 2 ∈ S := ⟨K, hk, (closedBall_subset_ball (by linarith : δ/2 < δ)).trans hδK⟩
  have hne : S.Nonempty := ⟨_, hδ'⟩
  let a := sSup S
  have ha : 0 < a := lt_of_lt_of_le (by linarith : 0 < δ/2) (le_csSup hbd hδ')
  have haR : a < R := (csSup_le hne hupp).trans_lt hr
  have hR := ha.trans haR
  obtain ⟨z, _, hz⟩ := hreach K hk (interior_subset h₀)
  let C := convexHull ℝ (insert z (closedBall (0 : V) a))
  have hc : Convex ℝ C := convex_convexHull _ _
  have hb : closedBall 0 a ⊆ C := (subset_insert _ _).trans (subset_convexHull _ _)
  have hzc : z ∈ C := subset_convexHull ℝ _ (mem_insert _ _)
  let y := (a/R) • z
  have hy : y ∈ interior C := by
    have h₀' : (0 : V) ∈ interior C := interior_mono hb
      (ball_subset_interior_closedBall (mem_ball_self ha))
    exact hc.openSegment_interior_self_subset_interior h₀' hzc
      ⟨1-a/R, a/R, sub_pos.mpr ((div_lt_one hR).mpr haR), div_pos ha hR, by ring,
        by simp [y]⟩
  have hy' : ‖y‖ = a := by
    rw [show y = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hR),
      hz, div_mul_cancel₀ _ hR.ne']
  let Q := fun B : Set V => ∀ t : ℝ, 0 < t → t < 1 →
    ∃ (L : Set V) (U : V ≃ₗᵢ[ℝ] V), P L ∧ ∀ v ∈ B, t • U v ∈ L
  have hQ : Q C := by
    intro t ht ht'
    obtain ⟨b, ⟨L, hL, hbL⟩, htb⟩ := exists_lt_of_lt_csSup hne
      (show t*a < sSup S from mul_lt_of_lt_one_left ha ht')
    have hzero : (0 : V) ∈ L := hbL (mem_closedBall_self ((mul_pos ht ha).le.trans htb.le))
    obtain ⟨w, hw, hw'⟩ := hreach L hL hzero
    let U := (ℝ ∙ (z-w))ᗮ.reflection
    have hz' : U z = w := Submodule.reflection_sub (hz.trans hw'.symm)
    refine ⟨L, U, hL, ?_⟩
    let F : V →ₗ[ℝ] V := t • (U.toLinearEquiv : V →ₗ[ℝ] V)
    change C ⊆ F ⁻¹' L
    refine convexHull_min ?_ ((hconv L hL).linear_preimage F)
    intro v hv
    change t • U v ∈ L
    rcases hv with rfl | hv
    · rw [hz']
      exact (hconv L hL).smul_mem_of_zero_mem hzero hw ⟨ht.le, ht'.le⟩
    · apply hbL
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        LinearIsometryEquiv.norm_map]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) ht.le).trans htb.le
  have hstable (L : Set V) (u : V) (hu : u ≠ 0) (hL : Q L) : Q (steiner (ℝ ∙ u) L) := by
    intro t ht ht'
    obtain ⟨L', U, hL', he⟩ := hL t ht ht'
    exact ⟨_, U, hstep _ (U u) (by simpa using hu) hL', steiner_similarity u U t he⟩
  obtain ⟨A, s, hA, hs, hsA⟩ := steiner_expand Q hstable hQ hc ha hb y hy hy'
  have hs' := ha.trans hs
  obtain ⟨t, ht, ht'⟩ := exists_between ((div_lt_one hs').mpr hs)
  have ht₀ := (div_pos ha hs').trans ht
  obtain ⟨L, U, hL, hinc⟩ := hA t ht₀ ht'
  have hmem : t * s ∈ S := by
    refine ⟨L, hL, fun v hv => ?_⟩
    have hv' : t⁻¹ • U.symm v ∈ closedBall 0 s := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₀),
        LinearIsometryEquiv.norm_map, inv_mul_le_iff₀ ht₀]
      exact mem_closedBall_zero_iff.mp hv
    simpa only [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ ht₀.ne'] using
      hinc _ (hsA hv')
  exact (not_lt_of_ge (le_csSup hbd hmem)) ((div_lt_iff₀ hs').mp ht)

end PachSelection
