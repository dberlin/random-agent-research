module

public import PlanarAll
public import PachBorelRate

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Set WithLp

abbrev planeLaw (μ : Measure (PachPoint 2)) := μ.map WithLp.ofLp

lemma plane_continuous : Continuous (WithLp.ofLp : PachPoint 2 → Plane) :=
  PiLp.continuous_ofLp 2 (fun _ => ℝ)

instance (μ : Measure (PachPoint 2)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (planeLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff plane_continuous.measurable.aemeasurable).mpr inferInstance

lemma plane_mass {μ : Measure (PachPoint 2)} [IsProbabilityMeasure μ] {S : Set Plane}
    (hs : 1/6 ≤ (planeLaw μ).real S) :
    ENNReal.ofReal (1/6) ≤ μ (WithLp.ofLp ⁻¹' closure S) := by
  have h := hs.trans (measureReal_mono subset_closure)
  rw [← Measure.map_apply plane_continuous.measurable isClosed_closure.measurableSet]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

lemma inside_closure {A B C : Set Plane} {p : Plane}
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, p ∈ convexHull ℝ ({x,y,z} : Set Plane))
    {x y z : Plane} (hx : x ∈ closure A) (hy : y ∈ closure B) (hz : z ∈ closure C) :
    p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  by_contra hn
  obtain ⟨f,a,hf,ha⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((show ({x,y,z} : Set Plane).Finite by simp).isClosed_convexHull ℝ) hn
  have ho : IsOpen (f ⁻¹' Iio a) := isOpen_Iio.preimage f.continuous
  have h₀ {w : Plane} (hw : w ∈ ({x,y,z} : Set Plane)) : w ∈ f ⁻¹' Iio a :=
    hf _ (subset_convexHull ℝ _ hw)
  obtain ⟨x',hx',hx''⟩ := mem_closure_iff.mp hx _ ho (h₀ (by simp))
  obtain ⟨y',hy',hy''⟩ := mem_closure_iff.mp hy _ ho (h₀ (by simp))
  obtain ⟨z',hz',hz''⟩ := mem_closure_iff.mp hz _ ho (h₀ (by simp))
  have hsub : ({x',y',z'} : Set Plane) ⊆ {w | f w < a} :=
    insert_subset hx' (insert_subset hy' (singleton_subset_iff.mpr hz'))
  exact ha.not_ge (le_of_lt (convexHull_min hsub (convex_halfSpace_lt f.toLinearMap.isLinear a)
    (h x' hx'' y' hy'' z' hz'')))

lemma transfer_hull {p : Plane} {x : Fin 3 → PachPoint 2}
    (hp : p ∈ convexHull ℝ ({(x 0).ofLp,(x 1).ofLp,(x 2).ofLp} : Set Plane)) :
    toLp 2 p ∈ convexHull ℝ (range x) := by
  let f : Plane →ₗ[ℝ] PachPoint 2 := (WithLp.linearEquiv 2 ℝ Plane).symm.toLinearMap
  have hsub : ({(x 0).ofLp,(x 1).ofLp,(x 2).ofLp} : Set Plane) ⊆
      f ⁻¹' convexHull ℝ (range x) := by
    have hh (i : Fin 3) : (x i).ofLp ∈ f ⁻¹' convexHull ℝ (range x) :=
      subset_convexHull ℝ _ (mem_range_self i)
    exact insert_subset (hh 0) (insert_subset (hh 1) (singleton_subset_iff.mpr (hh 2)))
  exact convexHull_min hsub ((convex_convexHull ℝ _).linear_preimage f) hp

theorem measure_guarantees_two : MeasureGuarantees 2 (1/6) := by
  intro μ _
  obtain ⟨p,hp⟩ := planar_sixth (planeLaw (μ 0)) (planeLaw (μ 1))
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := hp (planeLaw (μ 2)) inferInstance
  let S : Fin 3 → Set Plane := ![A,B,C]
  refine ⟨fun i => WithLp.ofLp ⁻¹' closure (S i),toLp 2 p,
    fun i => ⟨isClosed_closure.preimage plane_continuous,?_⟩,?_⟩
  · fin_cases i
    · exact plane_mass hA
    · exact plane_mass hB
    · exact plane_mass hC
  · intro x hx
    exact transfer_hull (inside_closure h (hx 0) (hx 1) (hx 2))

theorem guarantees_two : Guarantees 2 (1/6) := measure_guarantees_two.finite

theorem selection_lower_two : 1/6 ≤ selectionConstant 2 := guarantees_two.le_selectionConstant

end PachSelection.OppositeThirds
