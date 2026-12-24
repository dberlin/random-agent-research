module

public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {I V F : Type} [Fintype I] [LinearOrder I] [Field F] [AddCommGroup V] [Module F V]
variable {e corrected : I → Dual F V} {U S : Submodule F V} {H : Set I}

/-- Only earlier slab coordinates can affect the correction at a retained position. -/
def SlabTriangular (e corrected : I → Dual F V) (U : Submodule F V) (H : Set I) : Prop :=
  ∀ u : U, ∀ i ∉ H, (∀ j < i, j ∈ H → e j u = 0) → corrected i u = e i u

/-- The entire vector of corrections, including the discarded slab, comes from one vector. -/
def SlabCorrections (e corrected : I → Dual F V) (U S : Submodule F V) (H : Set I) : Prop :=
  ∀ u : U, ∃ w : S, (∀ j ∈ H, e j w = e j u) ∧ (∀ j ∉ H, e j w = e j u - corrected j u)

/-- Retained positions in the original pivot set. -/
def retainedPivots (e : I → Dual F V) (U : Submodule F V) (H : Set I) : Finset I :=
  (probePivots e U).filter fun i => i ∉ H

theorem mem_probePivots_iff_of_slabLift (tri : SlabTriangular e corrected U H)
    (lift : ∀ u : U, ∃ v : U, (∀ j ∈ H, e j v = 0) ∧ (∀ j ∉ H, e j v = corrected j u))
    {i : I} (hi : i ∉ H) :
    i ∈ probePivots e U ↔ ∃ u : U, corrected i u ≠ 0 ∧ ∀ j < i, j ∉ H → corrected j u = 0 := by
  rw [mem_probePivots]
  constructor
  · rintro ⟨u, hu, hz⟩
    refine ⟨u, ?_, fun j hj hjH => ?_⟩
    · rwa [tri u i hi (fun j hj _ => hz j hj)]
    · exact (tri u j hjH fun k hk _ => hz k (hk.trans hj)).trans (hz j hj)
  · rintro ⟨u, hu, hz⟩
    obtain ⟨v, hv, heq⟩ := lift u
    refine ⟨v, by rwa [heq i hi], fun j hj => ?_⟩
    by_cases h : j ∈ H
    · exact hv j h
    · exact (heq j h).trans (hz j hj h)

theorem mem_probePivots_iff_of_slabCorrections (tri : SlabTriangular e corrected U H)
    (sub : S ≤ U) (corr : SlabCorrections e corrected U S H) {i : I} (hi : i ∉ H) :
    i ∈ probePivots e U ↔ ∃ u : U, corrected i u ≠ 0 ∧ ∀ j < i, j ∉ H → corrected j u = 0 := by
  refine mem_probePivots_iff_of_slabLift tri ?_ hi
  intro u
  obtain ⟨w, hw, heq⟩ := corr u
  refine ⟨⟨u.val - w.val, U.sub_mem u.property (sub w.property)⟩, ?_, ?_⟩
  · intro j hj
    exact (map_sub (e j) u.val w.val).trans (sub_eq_zero.mpr (hw j hj).symm)
  · intro j hj
    exact (map_sub (e j) u.val w.val).trans (by rw [heq j hj, sub_sub_cancel])

/-- Arbitrary values on retained pivots are realized simultaneously by the corrected forms. -/
theorem interpolateSlab (tri : SlabTriangular e corrected U H) (a : I → F) :
    ∃ u : U, ∀ i ∈ retainedPivots e U H, corrected i u = a i := by
  let g : I → Dual F V := fun i => if i ∈ H then 0 else corrected i
  obtain ⟨u, hu⟩ := pivotRestriction_surjective g U (fun i => a i.val)
  refine ⟨u, fun i hi => ?_⟩
  obtain ⟨hp, hiH⟩ := Finset.mem_filter.mp hi
  obtain ⟨v, hv, hz⟩ := mem_probePivots.mp hp
  have pivot : i ∈ probePivots g U := by
    refine mem_probePivots.mpr ⟨v, ?_, fun j hj => ?_⟩
    · simpa only [g, ite_eq_right hiH, tri v i hiH (fun j hj _ => hz j hj)] using hv
    · by_cases h : j ∈ H
      · simp [g, h]
      · simp only [g, ite_eq_right h, tri v j h (fun k hk _ => hz k (hk.trans hj)), hz j hj]
  have h : g i u = a i := congrFun hu ⟨i, pivot⟩
  simpa only [g, ite_eq_right hiH] using h

/-- Corrections in `S` leave the normalized separating equation unchanged on `U`. -/
theorem normalSlabProbe (he : Function.Injective (fun v => fun i => e i v))
    {t : V} (ht : t ∉ S) (hU : U = S ⊔ Submodule.span F {t})
    (corr : SlabCorrections e corrected U S H) :
    ∃ c : I → F, (∀ i ∉ retainedPivots e U H, c i = 0) ∧
      (∀ v ∈ S, ∑ i, c i * corrected i v = 0) ∧ ∑ i, c i * corrected i t = 1 := by
  obtain ⟨c, hc, hz, hone⟩ := normalProbe e he S t ht
  rw [← hU] at hc
  let d : I → F := fun i => if i ∈ H then 0 else c i
  have eq (v : V) (hv : v ∈ U) : ∑ i, d i * corrected i v = ∑ i, c i * e i v := by
    obtain ⟨w, hw, heq⟩ := corr ⟨v, hv⟩
    calc
      _ = ∑ i, (c i * e i v - c i * e i w) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ H
        · simp [d, hi, hw i hi]
        · rw [← mul_sub, heq i hi, sub_sub_cancel]
          simp [d, hi]
      _ = _ := by rw [Finset.sum_sub_distrib, hz w w.property, sub_zero]
  have sub : S ≤ U := hU.symm ▸ le_sup_left
  have span : Submodule.span F {t} ≤ U := hU.symm ▸ le_sup_right
  refine ⟨d, ?_, fun v hv => (eq v (sub hv)).trans (hz v hv),
    (eq t (span (Submodule.subset_span (Set.mem_singleton t)))).trans hone⟩
  intro i hi
  by_cases h : i ∈ H
  · simp [d, h]
  · exact (ite_eq_right h).trans (hc i fun hp => hi (Finset.mem_filter.mpr ⟨hp, h⟩))

/-- Pivot identification, simultaneous interpolation and separation for a single slab. -/
theorem slabProbe (he : Function.Injective (fun v => fun i => e i v))
    {t : V} (ht : t ∉ S) (hU : U = S ⊔ Submodule.span F {t})
    (tri : SlabTriangular e corrected U H) (corr : SlabCorrections e corrected U S H) :
    (∀ i ∉ H, i ∈ probePivots e U ↔ ∃ u : U, corrected i u ≠ 0 ∧
      ∀ j < i, j ∉ H → corrected j u = 0) ∧
    (∀ a : I → F, ∃ u : U, ∀ i ∈ retainedPivots e U H, corrected i u = a i) ∧
    ∃ c : I → F, (∀ i ∉ retainedPivots e U H, c i = 0) ∧
      (∀ v ∈ S, ∑ i, c i * corrected i v = 0) ∧ ∑ i, c i * corrected i t = 1 := by
  have sub : S ≤ U := hU.symm ▸ le_sup_left
  exact ⟨fun _ hi => mem_probePivots_iff_of_slabCorrections tri sub corr hi,
    interpolateSlab tri, normalSlabProbe he ht hU corr⟩

#check mem_probePivots_iff_of_slabLift
#print axioms mem_probePivots_iff_of_slabLift
#check mem_probePivots_iff_of_slabCorrections
#print axioms mem_probePivots_iff_of_slabCorrections
#check interpolateSlab
#print axioms interpolateSlab
#check normalSlabProbe
#print axioms normalSlabProbe
#check slabProbe
#print axioms slabProbe
end SliceCore.Block
