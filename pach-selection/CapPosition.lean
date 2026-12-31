module

public import CapAffine

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset Module
variable {k : ℕ} {α : Type} [Fintype α]
local notation "ι" => Fin (k+1)
local notation "F" => PachPoint (k+1)

/-- The indexed sample is jointly in general position, not merely
    nonsingular when the chosen labels have distinct colors. -/
def General (y : α → F) := ∀ S : Finset α, S.card ≤ k+1 → LinearIndepOn ℝ y ↑S

omit [Fintype α] in
private lemma proper (y : α → F) (S : Finset α) (hs : S.card ≤ k) :
    Submodule.span ℝ (y '' (↑S : Set α)) ≠ ⊤ := by
  classical
  have h := (finrank_span_finset_le_card (R:=ℝ) (S.image y)).trans (card_image_le.trans hs)
  rw [coe_image,Set.finrank] at h
  intro hh
  rw [hh,finrank_top,finrank_euclideanSpace_fin] at h
  omega

private lemma chooseOutside (y : α → F) {A : Set F} (ha : volume A ≠ 0) :
    ∃ x ∈ A, ∀ S : Finset α, S.card ≤ k → x ∉ Submodule.span ℝ (y '' (↑S : Set α)) := by
  classical
  let B := fun S : {S : Finset α // S.card ≤ k} =>
    (↑(Submodule.span ℝ (y '' (↑S.val : Set α))) : Set F)
  have hz : volume (⋃ S, B S) = 0 := measure_iUnion_null fun S =>
    Measure.addHaar_submodule volume _ (proper y S.val S.property)
  by_contra! h
  exact ha (measure_mono_null (fun x hx => by
    obtain ⟨S,hs,hm⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨⟨S,hs⟩,hm⟩) hz)

omit [Fintype α] in
private lemma agree [DecidableEq α] (y : α → F) {S : Finset α} {a : α} (ha : a ∉ S) (x : F) :
    Set.EqOn y (Function.update y a x) (↑S : Set α) := by
  intro i hi
  exact (Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ (show i ∈ S from hi))) x y).symm

theorem joint (A : α → Set F) (ha : ∀ i, volume (A i) ≠ 0) :
    ∃ y : α → F, (∀ i, y i ∈ A i) ∧ General y := by
  classical
  suffices h : ∀ T : Finset α, ∃ y : α → F, (∀ i ∈ T, y i ∈ A i) ∧
      ∀ S : Finset α, S ⊆ T → S.card ≤ k+1 → LinearIndepOn ℝ y ↑S by
    obtain ⟨y,h₁,h₂⟩ := h univ
    exact ⟨y,fun i => h₁ i (mem_univ _),fun S => h₂ S (subset_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,?_⟩
    intro S hS _
    rw [subset_empty.mp hS,coe_empty]
    exact linearIndepOn_empty ℝ _
  | @insert a T hA ih =>
    obtain ⟨y,hy,hi⟩ := ih
    obtain ⟨x,hx,hfree⟩ := chooseOutside y (ha a)
    refine ⟨Function.update y a x,?_,?_⟩
    · intro i hi'
      rcases mem_insert.mp hi' with rfl | ht
      · rwa [Function.update_self]
      rw [← agree y hA x (show i ∈ (↑T : Set α) from ht)]
      exact hy i ht
    intro S hS hs
    by_cases h : a ∈ S
    · have sub : S.erase a ⊆ T := fun i hi' =>
        (mem_insert.mp (hS (mem_of_mem_erase hi'))).resolve_left (ne_of_mem_erase hi')
      have lt : (S.erase a).card ≤ k := by rw [card_erase_of_mem h]; omega
      have eq := agree y (notMem_erase a S) x
      have ind := (hi _ sub (by omega)).congr eq
      rw [← insert_erase h,coe_insert]
      apply ind.insert
      rw [Function.update_self,← eq.image_eq]
      exact hfree _ lt
    · have sub : S ⊆ T := fun i hi' =>
        (mem_insert.mp (hS hi')).resolve_left (fun he => h (he ▸ hi'))
      exact (hi S sub hs).congr (agree y h x)

end PachSelection.LiftBound.Cap
