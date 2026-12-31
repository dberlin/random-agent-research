module

public import PachUpperSupport
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Finset
variable {k : ℕ}

/-- Finite subhulls of a countable set form a countable directed family.
The closure of its hull adds no mass under an absolutely continuous law. -/
theorem inscribed_mass (μ : Measure (PachPoint k)) (ha : μ ≪ volume)
    (S : Set (PachPoint k)) {b : ℝ} (hs : ENNReal.ofReal b < μ S) :
    ∃ Y : Finset (PachPoint k), (↑Y : Set (PachPoint k)) ⊆ S ∧
      (interior (convexHull ℝ (↑Y : Set (PachPoint k)))).Nonempty ∧
      ENNReal.ofReal b < μ (convexHull ℝ (↑Y : Set (PachPoint k))) := by
  classical
  obtain ⟨R,hR,hr,hd⟩ := TopologicalSpace.exists_countable_dense_subset S
  let K := convexHull ℝ R
  have hc : S ⊆ K ∪ frontier K := by
    intro x hx
    have he : x ∈ closure K := closure_mono (subset_convexHull ℝ R) (hd hx)
    by_cases h : x ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨he,fun hi => h (interior_subset hi)⟩
  have hz : μ (frontier K) = 0 := ha ((convex_convexHull ℝ R).addHaar_frontier volume)
  have hm : ENNReal.ofReal b < μ K := hs.trans_le ((measure_mono hc).trans
    ((measure_union_le _ _).trans_eq (by rw [hz,add_zero])))
  let : Countable R := hR.to_subtype
  let Y (s : Finset R) := s.image (fun x => x.val)
  let H (s : Finset R) := convexHull ℝ (↑(Y s) : Set (PachPoint k))
  have hsub (s : Finset R) : (↑(Y s) : Set (PachPoint k)) ⊆ R := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact r.property
  have hdir : Directed (· ⊆ ·) H := by
    intro s t
    have hY : Monotone Y := Finset.image_mono (fun x : R => x.val)
    exact ⟨s ∪ t,convexHull_mono (Finset.coe_subset.mpr (hY subset_union_left)),
      convexHull_mono (Finset.coe_subset.mpr (hY subset_union_right))⟩
  have hu : K ⊆ ⋃ s, H s := by
    unfold K
    rw [convexHull_eq_union_convexHull_finite_subsets]
    apply Set.iUnion_subset
    intro s
    apply Set.iUnion_subset
    intro h
    let t := s.attach.image (fun i => (⟨i.val,h i.property⟩ : R))
    apply Set.subset_iUnion_of_subset t
    apply convexHull_mono
    intro x hx
    exact mem_image.mpr ⟨⟨x,h hx⟩,mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩,rfl⟩
  have hlt := hm.trans_le (measure_mono hu)
  rw [hdir.measure_iUnion] at hlt
  obtain ⟨s,hs'⟩ := lt_iSup_iff.mp hlt
  refine ⟨Y s,(hsub s).trans hr,?_,hs'⟩
  by_contra hempty
  have hs₀ : μ (frontier (H s)) = 0 := ha ((convex_convexHull ℝ _).addHaar_frontier volume)
  have hs₁ : H s ⊆ frontier (H s) := fun x hx => ⟨subset_closure hx,fun hi => hempty ⟨x,hi⟩⟩
  have hzero := measure_mono_null hs₁ hs₀
  rw [hzero] at hs'
  exact (not_lt_of_ge bot_le) hs'

end PachSelection
