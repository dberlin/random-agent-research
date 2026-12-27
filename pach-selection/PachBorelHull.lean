module

public import PachConstant

/-! # Passing a common rainbow-hull point to an ultrafilter limit -/

@[expose] public section
namespace PachSelection

open Filter Metric Topology

/-- A single ultrafilter and point work for all rainbow tuples of limit
    points. A strictly separating halfspace would contain a simultaneous
    approximating tuple, and hence its prescribed common point. -/
theorem exists_limit_hull {k : ℕ} (p : ℕ → PachPoint k)
    (Y : ℕ → Fin (k+1) → Set (PachPoint k)) {R : ℝ}
    (hb : ∀ᶠ j : ℕ in atTop, p j ∈ closedBall 0 R)
    (hp : ∀ j, ∀ x : Fin (k+1) → PachPoint k, (∀ i, x i ∈ Y j i) →
      p j ∈ convexHull ℝ (Set.range x)) :
    ∃ (u : Ultrafilter ℕ) (z : PachPoint k), (u : Filter ℕ) ≤ atTop ∧
      ∀ x : Fin (k+1) → PachPoint k,
        (∀ i, ∀ V ∈ 𝓝 (x i), ∀ᶠ j in (u : Filter ℕ), (Y j i ∩ V).Nonempty) →
        z ∈ convexHull ℝ (Set.range x) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : PachPoint k) R).ultrafilter_le_nhds'
    (Ultrafilter.map p u) (Ultrafilter.mem_map.mpr (hb.filter_mono hu))
  have hlim : Tendsto p (u : Filter ℕ) (𝓝 z) := hz
  refine ⟨u, z, hu, fun x hx => ?_⟩
  by_contra hn
  obtain ⟨f, a, hsep, hlt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range x).isClosed_convexHull ℝ) hn
  have hall : ∀ᶠ j in (u : Filter ℕ), ∀ i, (Y j i ∩ f ⁻¹' Set.Iio a).Nonempty :=
    eventually_all.mpr fun i => hx i _ (f.continuous.continuousAt
      (Iio_mem_nhds (hsep _ (subset_convexHull ℝ _ (Set.mem_range_self i)))))
  have hout : ∀ᶠ j in (u : Filter ℕ), a < f (p j) :=
    (f.continuous.continuousAt.tendsto.comp hlim) (Ioi_mem_nhds hlt)
  obtain ⟨j, hj, hj'⟩ := (hall.and hout).exists
  choose y hy using hj
  have hsub : Set.range y ⊆ {w | f w < a} := by
    rintro _ ⟨i, rfl⟩
    exact (hy i).2
  exact hj'.not_ge (le_of_lt (convexHull_min hsub (convex_halfSpace_lt f.toLinearMap.isLinear a)
    (hp j y fun i => (hy i).1)))

end PachSelection
