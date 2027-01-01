module

public import FaceLinearRows
public import FacePositiveRows

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Real GramLift.Layer GramLift.Rounding
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def high (I L : Finset ι) := L.filter (fun i => 8*0.0000002 ≤ GramLift.Layer.row F.signedEntry I i)

def highMass (I J : Finset ι) := ∑ i ∈ J, GramLift.Layer.row F.signedEntry I i

lemma low_rows (hn : ∀ i j, 0 ≤ F.signedEntry i j) {I L R : Finset ι}
    (hl : L ⊆ I) (hr : R ⊆ L \ F.high I L) (i : ι) (hi : i ∈ R) :
    (∑ j ∈ R, |F.signedEntry i j|) ≤ 0.00001 := by
  have h : GramLift.Layer.row F.signedEntry I i < 8*0.0000002 := lt_of_not_ge fun hh =>
    (mem_sdiff.mp (hr hi)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hr hi)).1,hh⟩)
  rw [sum_congr rfl (fun j (_ : j ∈ R) => abs_of_nonneg (hn i j))]
  exact (sum_le_sum_of_subset_of_nonneg ((hr.trans sdiff_subset).trans hl)
    (fun j _ _ => hn i j)).trans (h.le.trans (by norm_num))

lemma low_spectral (hn : ∀ i j, 0 ≤ F.signedEntry i j) {I L R : Finset ι}
    (hl : L ⊆ I) (hr : R ⊆ L \ F.high I L) : spectral (blockOf F.signedEntry R) 0.00001 := by
  intro v
  have ht := F.row_to_rayleigh (F.low_rows hn hl hr) (liftTo R v)
  have hsum (f : ι → ℝ) : (∑ i ∈ R, f i) = ∑ i : ↥R, f i.val := (sum_attach R f).symm
  have he (i : ↥R) : liftTo R v i.val = v i := lift_in R v _ i.property
  simp only [hsum,he] at ht
  exact ht

namespace Clipped
variable {F : FacetWeights n} {C : Clipped F q}

def retained (C : Clipped F q) (L : Finset ι) := C.kept L \ F.high (C.heavy ∪ L) L

lemma retained_sub (C : Clipped F q) (L : Finset ι) :
    C.retained L ⊆ L \ F.high (C.heavy ∪ L) L := by
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩

theorem low_squares (hq : 4 ≤ q) (hqn : q ≤ n) (hn : ∀ i j, 0 ≤ F.signedEntry i j)
    (hX : F.LightMass q) {L : Finset ι} (hl : L ⊆ C.light) (hc : L.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits L)) :
    squares F (C.retained L) ≤ 0.001*max (C.variation (bits L)) 0 + 0.000000001 := by
  let R := C.retained L
  rcases eq_empty_or_nonempty R with h|h
  · change squares F R ≤ _
    rw [h,squares,sum_empty]; positivity
  have : Nonempty ↥R := h.to_subtype
  have hr : R ⊆ L := (C.retained_sub L).trans sdiff_subset
  have ha (i : ι) (hi : i ∈ R) : C.a i ≤ 1/2 := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hs := F.low_spectral hn subset_union_right (C.retained_sub L)
  have ht := projected_payment hs (fun i j => F.signed_symm i.val j.val)
    (fun i => by simp [blockOf,signedEntry]) (by norm_num)
    (selected_sign hr ha hl hc hm hq hqn (F.small_positive_of_mass hX) h)
  rw [← squares_eq] at ht
  let V := C.variation (bits L)
  have hv : 0 ≤ max V 0 := le_max_right _ _
  have hu : 0.00001*π*(48*V+768*0.00000001+4*0.00001) ≤
      0.00001*4*(48*max V 0+768*0.00000001+4*0.00001) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 0.00001*π by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_four.le (by norm_num)) (by positivity))
    linarith only [le_max_left V 0]
  change squares F R ≤ 0.001*max V 0+0.000000001
  linarith only [ht,hu,hv]

end Clipped
end PachSelection.FacetWeights
