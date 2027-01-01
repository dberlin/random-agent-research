module

public import FaceCutMean
public import FaceCutSlices

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open ApexSection PolarComparison FacetSimplex Spherical MeasureTheory Set WithLp Finset
open scoped RealInnerProductSpace
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {r : ι → ThreeVec}

structure TripleChart (I : Finset ι) (r : ι → ThreeVec) where
  cone : Cone 2
  z : Space
  e : Frame z
  L : Change 2
  chart : PolarComparison.Chart cone e L
  rows : ∀ x : Space, x ∈ cone ↔ ∀ i ∈ I, 0 ≤ r i ⬝ᵥ x.ofLp

lemma dot_inner (a : ThreeVec) (x : Space) : a ⬝ᵥ x.ofLp = ⟪toLp 2 a,x⟫ := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,ofLp_toLp]

lemma independent_triple (p : Fin 3 ≃ ↥I)
    (hs : ∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, r i ⬝ᵥ x = z i) :
    LinearIndependent ℝ (fun j => (toLp 2 (r (p j).val) : Space)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨x,hx⟩ := hs (fun j => if j = (p i).val then 1 else 0)
  have he (j : Fin 3) : ⟪(toLp 2 (r (p j).val) : Space),toLp 2 x⟫ = if j=i then 1 else 0 := by
    rw [← dot_inner,ofLp_toLp,hx _ (p j).property]
    simp only [Subtype.val_inj,p.injective.eq_iff]
  have hh := congrArg (fun y : Space => ⟪y,toLp 2 x⟫) ha
  simp only [sum_inner,real_inner_smul_left,he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,inner_zero_left] at hh
  exact hh

lemma chart_exists (hc : I.card = 3)
    (hs : ∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, r i ⬝ᵥ x = z i) : Nonempty (TripleChart I r) := by
  let p := (Finset.equivFinOfCardEq hc).symm
  let v := fun i => (toLp 2 (r (p i).val) : Space)
  have hi : LinearIndependent ℝ v := independent_triple p hs
  obtain ⟨_,z,e,_,_,_,_,_,h⟩ := centered_chart (m := 2) v hi
  refine ⟨⟨_,z,e,_,h,?_⟩⟩
  intro x
  change x.ofLp ∈ directions (dual (PointedCone.hull ℝ (Set.range v))) ↔ _
  rw [directions_dual]
  constructor
  · intro h' i hi'
    obtain ⟨j,hj⟩ := p.surjective ⟨i,hi'⟩
    have he : 0 ≤ r (p j).val ⬝ᵥ x.ofLp := h' j
    rw [hj] at he
    exact he
  exact fun h' j => h' _ (p j).property

variable (T : TripleChart I r)

omit [DecidableEq ι] in
lemma TripleChart.measurable : MeasurableSet (T.cone : Set Space) := by
  have he : (T.cone : Set Space) = ⋂ i : ↥I, {x : Space | 0 ≤ r i.val ⬝ᵥ x.ofLp} := by
    ext x; simp [T.rows]
  rw [he]
  exact MeasurableSet.iInter fun i => (isClosed_le continuous_const
    (show Continuous (fun x : Space => r i.val ⬝ᵥ x.ofLp) by unfold dotProduct; fun_prop)).measurableSet

omit [DecidableEq ι] in
lemma TripleChart.mask_ae (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) (f : Space → ℝ) :
    (fun x => f (toLp 2 x)*mask I r x) =ᵐ[iid (Fin 3)]
    fun x => (T.cone : Set Space).indicator f (toLp 2 x) := by
  have hh : ∀ᵐ x ∂iid (Fin 3), ∀ i : ↥I, r i.val ⬝ᵥ x ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    apply row_nonzero_ae
    intro hz
    have h := hr _ i.property
    rw [hz,zero_dotProduct] at h
    exact zero_ne_one h
  filter_upwards [hh] with x hx
  by_cases h : (toLp 2 x : Space) ∈ T.cone
  · rw [indicator_of_mem h]
    have hm : mask I r x = 1 := Finset.prod_eq_one fun i hi =>
      ite_eq_left (((T.rows _).mp h i hi).lt_of_ne (hx ⟨i,hi⟩).symm)
    rw [hm,mul_one]
  rw [indicator_of_notMem h]
  rw [T.rows] at h
  push Not at h
  obtain ⟨i,hi,hx'⟩ := h
  have hm : mask I r x = 0 := Finset.prod_eq_zero hi (ite_eq_right hx'.le.not_gt)
  rw [hm,mul_zero]

end PachSelection.Orthant.Localization
