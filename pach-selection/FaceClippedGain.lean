module

public import FaceClippedBlock
public import FaceClippedFraction

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open GramLift GramLift.Rounding Orthant Finset Matrix
variable {n q : ℕ} {F : FacetWeights n}
local notation "ι" => Fin (n+2)

namespace Clipped
variable {C : Clipped F q}

theorem high_saving {J : Finset ι} (hj : J ⊆ C.light) (hc : J.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits J))
    (hq : 4 ≤ q) (hqn : q ≤ n) (hX : SmallPositive F q) (hx : Restricted q 0.0001 F.signedEntry)
    (hw : ∃ i, 0.001 < (q:ℝ)*F.w i) :
    squares F (C.heavy ∪ J) < C.saving (bits J)-(q:ℝ)*(q-1)*s n := by
  have hd : fraction n q ≤ 0.0004 := (restricted_fraction (by omega) hqn hx).trans (by norm_num)
  have hb := C.base_gain hqn (hd.trans (by norm_num))
  have hp := C.cost_floor hd hw
  have hv := C.max_variation (b := 0.00000001) (by omega) hqn (by norm_num) hX (C.binary_bits hj hc) hm
  have hs := selected_squares hj hc hm hd hq hqn hX hx
  rw [C.saving_identity]
  rcases le_total 0 (C.variation (bits J)) with h|h
  · rw [max_eq_left h] at hs
    linarith only [hb,hp,h,hs]
  rw [max_eq_right h] at hs
  linarith only [hb,hp,hv,hs]

lemma regular_ratio (hc : 4 ≤ q) (hqn : q ≤ n) :
    0 < 1+s n-(q:ℝ)*s n ∧ 1+s n-(q:ℝ)*s n ≤ 1 := by
  have hu : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hl : (4:ℝ) ≤ q := by exact_mod_cast hc
  have hs : 0 ≤ s n := by unfold s; positivity
  constructor
  · unfold s
    field_simp
    linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_right hl hs,hs]

lemma strict_block {J : Finset ι} (hj : J ⊆ C.light) (hc : J.card = C.count)
    (hq : 4 ≤ q) (hqn : q ≤ n) (hx : Restricted q 0.0001 F.signedEntry)
    (hg : squares F (C.heavy ∪ J) < C.saving (bits J)-(q:ℝ)*(q-1)*s n) :
    let I := C.heavy ∪ J
    trial (block I (regular n)) 1 < trial (block I F.covariance) (restrictTo I (C.lengths J)) := by
  let I := C.heavy ∪ J
  have hi : I.card = q := block_count hj hc hqn
  have hu : Fintype.card ↥I = q := (Fintype.card_coe I).trans hi
  have hne : I.Nonempty := card_pos.mp (by omega)
  let : Nonempty ↥I := hne.to_subtype
  have hl := F.actual_lower (I := I) (fun v => (le_abs_self _).trans
    ((hx I hi.le v).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  have ha := F.actual_pos hl
  have hb := block_posDef (regular_positive (show I.card < n+2 by omega))
  have hd (i : ↥I) : block I F.covariance i i = 1 := by simp [block,covariance]
  have hd₀ (i : ↥I) : block I (regular n) i i = 1 := by simp [block,regular]
  obtain ⟨hr,hr'⟩ := regular_ratio hq hqn
  refine variable_trial ha hd hl hb hd₀ (C.selected_length hj) hr hr' ?_ ?_
  · rw [regular_block_eq,reference_energy,hu]
  rw [displacement_identity,hu]
  have he := C.saving_block hj
  dsimp only at he
  rw [show (C.heavy ∪ J).card = q from hi] at he
  change squares F I < _ at hg
  change (q:ℝ)-restrictTo I (C.lengths J) ⬝ᵥ block I F.covariance *ᵥ restrictTo I (C.lengths J) = _ at he
  linarith only [he,hg]

end Clipped

open Clipped

/-- The alternative to the small-weight theorem produces an actual strict
trial, without any sign assumption outside the tested nonnegative blocks. -/
theorem restricted_high_trial (hw : ∃ i, 0.001 < (q:ℝ)*F.w i) (hq : 4 ≤ q) (hqn : q ≤ n)
    (hx : Restricted q 0.0001 F.signedEntry) (hX : SmallPositive F q) :
    ∃ I : Finset ι, I.card = q ∧ ∃ t : ↥I → ℝ, (∀ i, 1 ≤ t i) ∧
      trial (block I (regular n)) 1 < trial (block I F.covariance) t := by
  obtain ⟨C⟩ := exists_clipped F (by omega : 0 < q) hqn
  obtain ⟨J,hj,hc,hm⟩ := C.maximal hqn
  exact ⟨C.heavy ∪ J,block_count hj hc hqn,_,C.selected_length hj,
    strict_block hj hc hq hqn hx (high_saving hj hc hm hq hqn hX hx hw)⟩

end PachSelection.FacetWeights
