import Dictionary
import Threshold

/-! The incidence dictionary of a finite label list, without externally
supplied rows, purity, covers, or positive-load estimates. -/
namespace IntersectionProtocol.Types
open Finset Layer Blocks
variable {α : Type*} [DecidableEq α] [Fintype α]

def cell (P : Finset (Finset α)) (x : α) :=
  univ.filter fun y => ∀ S ∈ P, (x ∈ S ↔ y ∈ S)

def parts (P : Finset (Finset α)) (Z : Finset α) := Z.image (cell P)

def blocks (P : Finset (Finset α)) := P.biUnion (parts P)

variable (P : Finset (Finset α))

theorem self (x : α) : x ∈ cell P x := by simp [cell]

theorem equal {x y : α} (h : y ∈ cell P x) : cell P x = cell P y := by
  ext z
  simp only [cell, mem_filter, mem_univ, true_and] at h ⊢
  exact ⟨fun hz S hs => (h S hs).symm.trans (hz S hs), fun hz S hs => (h S hs).trans (hz S hs)⟩

theorem point {C : Finset α} (hc : C ∈ blocks P) {x : α} (hx : x ∈ C) : C = cell P x := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hc
  obtain ⟨y, _, rfl⟩ := mem_image.mp h
  exact equal P hx

theorem ne {C : Finset α} (hc : C ∈ blocks P) : C.Nonempty := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hc
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  exact ⟨x, self P x⟩

theorem dis (i j : ↥(blocks P)) (h : i ≠ j) : Disjoint i.val j.val := by
  refine disjoint_left.mpr fun x hi hj => h (Subtype.ext ?_)
  exact (point P i.property hi).trans (point P j.property hj).symm

theorem sub {Z : Finset α} (hz : Z ∈ P) {C : Finset α} (hc : C ∈ parts P Z) : C ⊆ Z := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  exact fun _ h => ((mem_filter.mp h).2 Z hz).mp hx

theorem union (Z : Finset α) : Z ⊆ (parts P Z).biUnion id := fun x hx =>
  mem_biUnion.mpr ⟨cell P x, mem_image_of_mem _ hx, self P x⟩

abbrev name (i : ↥(blocks P)) := i.val

theorem cover {Z : Finset α} (hz : Z ∈ P) :
    Z ⊆ (Threshold.contained univ (name P) Z).biUnion (name P) := by
  intro x hx
  have h : cell P x ∈ parts P Z := mem_image_of_mem _ hx
  let i : ↥(blocks P) := ⟨cell P x, mem_biUnion.mpr ⟨Z, hz, h⟩⟩
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, sub P hz h⟩, self P x⟩

theorem count (Z : Finset α) : (Threshold.contained univ (name P) Z).card ≤ (parts P Z).card := by
  apply card_le_card_of_injOn (name P) _ Subtype.val_injective.injOn
  intro i hi
  obtain ⟨x, hx⟩ := ne P i.property
  exact mem_image.mpr ⟨x, (mem_filter.mp hi).2 hx, (point P i.property hx).symm⟩

theorem dictionary (g w q : ℕ) (hw : 0 < w) (hq : 0 < q)
    (width : ∀ Z ∈ P, (parts P Z).card ≤ w) : Dictionary P (blocks P) g w q 1 w := by
  refine ⟨hw, hq, fun _ h => ne P h, ?_, ?_, ?_⟩
  · intro x
    refine card_le_one.mpr fun C hc D hd => ?_
    obtain ⟨c, h⟩ := mem_filter.mp hc
    obtain ⟨d, g⟩ := mem_filter.mp hd
    exact (point P c h).trans (point P d g).symm
  · intro Z hz
    refine ⟨parts P Z, fun _ h => mem_biUnion.mpr ⟨Z, hz, h⟩, width Z hz, fun _ h => sub P hz h, ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr (union P Z)]; simp
  · intro Z hz
    have hsub : parts P Z ⊆ blocks P := fun _ h => mem_biUnion.mpr ⟨Z, hz, h⟩
    rw [← sum_subset hsub (f := fun C => mass (uniform id C) Z) (by
      intro C hc hne
      refine sum_eq_zero fun x hx => ?_
      have hn : x ∉ C := fun h => hne (mem_image.mpr ⟨x, hx, (point P hc h).symm⟩)
      simp [uniform, hn])]
    calc _ = ∑ _C ∈ parts P Z, (1 : ℝ) := by
            refine sum_congr rfl fun C hc => ?_
            rw [uniform_mass id C Z (sub P hz hc)]
            simp [ne P (hsub hc)]
      _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast width Z hz
end IntersectionProtocol.Types
