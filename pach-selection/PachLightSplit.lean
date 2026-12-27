module

public import Mathlib

/-! Splitting off a single coordinate, for both Haar measures and probability laws. -/

@[expose] public section
namespace PachSelection
open Finset MeasureTheory
noncomputable section

variable {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]

/-- The other coordinates do not include a dummy variable at the chosen index. -/
def lightSplit (X : I → Type*) [∀ i, MeasurableSpace (X i)] (i : I) :
    (∀ j, X j) ≃ᵐ X i × (∀ j : {k // k ≠ i}, X j) where
  toEquiv := Equiv.piSplitAt i X
  measurable_toFun := by
    change Measurable (fun f : ∀ j, X j => (f i, fun j : {k // k ≠ i} => f j))
    fun_prop
  measurable_invFun := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simpa [Equiv.piSplitAt] using
        (measurable_fst (α := X i) (β := ∀ k : {l // l ≠ i}, X k))
    · simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_eq_right h]
      fun_prop

@[simp] theorem lightSplit_self (i : I) (q : X i × (∀ j : {k // k ≠ i}, X j)) :
    (lightSplit X i).symm q i = q.1 := by simp [lightSplit, Equiv.piSplitAt]

@[simp] theorem lightSplit_other (i : I) (q : X i × (∀ j : {k // k ≠ i}, X j))
    (j : {k // k ≠ i}) : (lightSplit X i).symm q j = q.2 j := by
  simp [lightSplit, Equiv.piSplitAt, j.property]

variable [Fintype I]
theorem lightSplit_preserving (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : I) :
    MeasurePreserving (lightSplit X i).symm
      ((μ i).prod (Measure.pi fun j : {k // k ≠ i} => μ j)) (Measure.pi μ) := by
  refine ⟨(lightSplit X i).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have he : (lightSplit X i).symm ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (fun j : {k // k ≠ i} => s j) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨by simpa using h i, fun j => by simpa using h j.val⟩
    · rintro ⟨h,g⟩ j
      by_cases hj : j = i
      · subst j; simpa
      · simpa using (show (lightSplit X i).symm q (⟨j,hj⟩ : {l // l ≠ i}) ∈ s j from
          by rw [lightSplit_other]; exact g ⟨j,hj⟩)
  rw [MeasurableEquiv.map_apply, he, Measure.prod_prod, Measure.pi_pi,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => μ j (s j)) i]

end
end PachSelection
