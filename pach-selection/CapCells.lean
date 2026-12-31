module

public import CapAllocation

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric Finset OrthantWitness
variable {k : ℕ} {α : Type}
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

/-- Finite labeled Borel partition. -/
structure Partition (k : ℕ) (α : Type) where
  tag : PachPoint k → α
  measurable : ∀ i, MeasurableSet (tag ⁻¹' {i})

namespace Partition
variable (P : Partition k α)

def piece (a : α) := P.tag ⁻¹' {a}

def weight (μ : Measure E) (a : α) := μ.real (P.piece a)

lemma covers : (⋃ i, P.piece i) = Set.univ := by
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨P.tag x,rfl⟩

lemma disjoint : Pairwise (Function.onFun Disjoint P.piece) := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj => h ((show _ = i from hi).symm.trans hj)

variable [Fintype α]

lemma total (μ : Measure E) [IsProbabilityMeasure μ] : (∑ i, P.weight μ i) = 1 := by
  unfold weight
  rw [← measureReal_iUnion_fintype P.disjoint P.measurable,P.covers,probReal_univ]

lemma integral (μ : Measure E) {f : E → ℝ} (h : Integrable f μ) :
    (∑ i, ∫ x in P.piece i, f x ∂μ) = ∫ x, f x ∂μ := by
  have hm (i : α) : MeasurableSet (P.piece i) := P.measurable i
  rw [← integral_iUnion_fintype hm P.disjoint (fun _ => h.integrableOn),P.covers,setIntegral_univ]

lemma aggregate (μ : Measure E) [IsProbabilityMeasure μ] {B : Set E} (hB : MeasurableSet B) :
    (∑ i, μ.real (P.piece i ∩ B)) = μ.real B := by
  have h : Pairwise (Function.onFun Disjoint (fun i => P.piece i ∩ B)) :=
    fun _ _ hij => (P.disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [← measureReal_iUnion_fintype h (fun i => (P.measurable i).inter hB),← Set.iUnion_inter,
    P.covers,Set.univ_inter]

end Partition

/-- Simultaneously refine a finite obstruction grid and a fine mesh on
    the compact support, using no continuity of the first grid. -/
theorem refine_grid {K : Set E} (hK : IsCompact K) (q : E → E) (hq : Measurable q)
    (hf : (Set.range q).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ (α : Type) (_ : Fintype α) (P : Partition k α),
      (∀ x y, P.tag x = P.tag y → q x = q y) ∧
      ∀ x ∈ K, ∀ y ∈ K, P.tag x = P.tag y → dist (direction x).val (direction y).val ≤ η := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have hd := hK.uniformContinuousOn_of_continuous
    (continuous_subtype_val.comp continuous_direction).continuousOn
  obtain ⟨δ,hδ,small⟩ := Metric.uniformContinuousOn_iff.mp hd η hη
  obtain ⟨g,hg,fg,ht⟩ := exists_finite_grid k
  obtain ⟨m,hm⟩ := (ht R (δ/3) (by positivity)).exists
  let A := Set.range q × Set.range (g m)
  let := hf.fintype
  let := (fg m).fintype
  let tag (x : E) : A := (⟨q x,x,rfl⟩,⟨g m x,x,rfl⟩)
  have measurable (i : A) : MeasurableSet (tag ⁻¹' {i}) := by
    have e : tag ⁻¹' {i} = (q ⁻¹' {i.1.val}) ∩ (g m ⁻¹' {i.2.val}) := by
      ext x
      change tag x = i ↔ q x = i.1.val ∧ g m x = i.2.val
      constructor
      · intro h
        exact ⟨congrArg (fun z : A => z.1.val) h,congrArg (fun z : A => z.2.val) h⟩
      · rintro ⟨h₁,h₂⟩
        exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    rw [e]
    exact (hq (measurableSet_singleton _)).inter (hg m (measurableSet_singleton _))
  refine ⟨A,inferInstance,⟨tag,measurable⟩,fun _ _ h => congrArg (fun z : A => z.1.val) h,?_⟩
  intro x hx y hy he
  have e : g m x = g m y := congrArg (fun z : A => z.2.val) he
  apply le_of_lt
  apply small x hx y hy
  have hl := hm x (hR hx)
  rw [e] at hl
  exact (dist_triangle_left x y (g m y)).trans_lt ((add_le_add hl (hm y (hR hy))).trans_lt (by linarith))

end PachSelection.LiftBound.Cap
