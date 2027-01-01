module

public import FaceLinearLow

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Real GramLift GramLift.Layer
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma charge_high (hq : 2 ≤ q) (hm : F.LightMass q) (hn : ∀ i j, 0 ≤ F.signedEntry i j)
    (I B : Finset ι) : (∑ i ∈ B, F.charge I i) ≤ 0.000000001*F.highMass I B := by
  rw [highMass,mul_sum]
  exact sum_le_sum (fun i _ => F.charge_le hq hm hn I i)

lemma high_mass_nn (hn : ∀ i j, 0 ≤ F.signedEntry i j) (I B : Finset ι) : 0 ≤ F.highMass I B :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j

namespace Clipped
variable {F : FacetWeights n} {C : Clipped F q}

lemma charge_heavy {I : Finset ι} (hi : C.heavy ⊆ I) (hs : ∀ i ∈ I, F.sizeOn I i ≤ 1) :
    (∑ i ∈ C.heavy, F.charge I i) ≤ 0.904*C.heavy.card := by
  have h := sum_le_sum (s := C.heavy) fun i hi' => heavy_row (show 0 ≤ F.sizeOn I i from sqrt_nonneg _)
    (hs i (hi hi'))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

lemma charge_omitted (hq : 2 ≤ q) (hm : F.LightMass q) (hn : ∀ i j, 0 ≤ F.signedEntry i j)
    {L : Finset ι} (hl : L ⊆ C.light) (hδ : fraction n q ≤ 0.0004) :
    let I := C.heavy ∪ L
    (∑ i ∈ (L \ C.kept L) \ F.high I L, F.charge I i) ≤ 0.00000001*C.spread := by
  let I := C.heavy ∪ L
  let O := (L \ C.kept L) \ F.high I L
  have hh (i : ι) (hi : i ∈ O) : F.charge I i ≤ 0.000000001 := by
    have ht : GramLift.Layer.row F.signedEntry I i < 8*0.0000002 := lt_of_not_ge fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,h⟩)
    linarith only [ht,F.charge_le hq hm hn I i]
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at he
  have hc : (O.card:ℝ) ≤ 5*C.spread := (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (omitted_light hl hδ)
  change (∑ i ∈ O, F.charge I i) ≤ _
  linarith only [he,hc,C.spread_nonneg]

lemma charge_partition (C : Clipped F q) {L : Finset ι} (hl : L ⊆ C.light) :
    let I := C.heavy ∪ L
    let B := F.high I L
    (∑ i ∈ I \ C.retained L, F.charge I i) = (∑ i ∈ C.heavy, F.charge I i)+
      (∑ i ∈ B, F.charge I i)+(∑ i ∈ (L \ C.kept L) \ B, F.charge I i) := by
  let I := C.heavy ∪ L
  let B := F.high I L
  have hb : B ⊆ L := filter_subset _ _
  have hd : Disjoint C.heavy L := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hl hj)) hi
  have he : I \ C.retained L = (C.heavy ∪ B) ∪ ((L \ C.kept L) \ B) := by
    ext i
    have ha : i ∈ C.kept L → i ∈ L := fun h => (mem_filter.mp h).1
    have hh : i ∈ C.heavy → i ∉ L := fun h => disjoint_left.mp hd h
    have hc : i ∈ B → i ∈ L := fun h => hb h
    change i ∈ (C.heavy ∪ L) \ (C.kept L \ B) ↔ _
    simp only [mem_union,mem_sdiff]
    tauto
  have hd' : Disjoint (C.heavy ∪ B) ((L \ C.kept L) \ B) := by
    refine disjoint_left.mpr fun _ hi hj => ?_
    rcases mem_union.mp hi with h|h
    · exact disjoint_left.mp hd h (mem_sdiff.mp (mem_sdiff.mp hj).1).1
    exact (mem_sdiff.mp hj).2 h
  dsimp only
  rw [he,sum_union hd',sum_union (hd.mono_right hb)]

end Clipped
end PachSelection.FacetWeights
