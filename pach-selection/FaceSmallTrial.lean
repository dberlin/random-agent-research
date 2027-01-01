module

public import FaceSectionInputs

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant GramLift Real
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma small_trial {I : Finset ι} {Z : ℝ} (hI : 4 ≤ I.card) (hc : I.card < n+2)
    (hr : 0.998 ≤ 1+s n-I.card*s n) (hz : 0 < Z) (hs : Z/8 ≤ F.S I)
    (hh : (∑ i ∈ I, ∑ j ∈ I, F.H i j ^ 2) < 0.14*Z)
    (hl : ∀ v : ι → ℝ, (∑ i ∈ I, ∑ j ∈ I, v i*F.signedEntry i j*v j) ≤ 0.002*(∑ i ∈ I, v i^2)) :
    trial (block I (regular n)) 1 < trial (block I F.covariance) 1 := by
  have hne : I.Nonempty := card_pos.mp (by omega)
  let : Nonempty (↥I) := hne.to_subtype
  have ha := F.actual_pos (F.actual_lower hl)
  have hb := block_posDef (regular_positive hc)
  rw [regular_block_eq] at hb ⊢
  have hd (i : ↥I) : block I F.covariance i i = 1 := by simp [block,covariance]
  have hsn : 0 ≤ s n := by unfold s; positivity
  have h' := unit_trial_support ha hd hb hsn (by norm_num : (0:ℝ) < 0.998) hr
    (by rw [Fintype.card_coe]) (F.actual_lower hl)
  rw [← Fintype.card_coe] at h'
  rw [F.unit_energy_gain,F.square_displacement] at h'
  have hq : (4:ℝ) ≤ Fintype.card (↥I) := by rw [Fintype.card_coe]; exact_mod_cast hI
  let r := 1+s n-Fintype.card (↥I)*s n
  have hr₀ : 0 < r := by unfold r; rw [Fintype.card_coe]; linarith only [hr]
  have hden : r*(1+s n) ≤ 1 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hq hsn,
      mul_le_mul_of_nonneg_right hq (sq_nonneg (s n)),hsn,sq_nonneg (s n)]
  have h₁ : Z/4 ≤ 2*F.S I/(r*(1+s n)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hden hz.le,hs]
  have ht : 0 < log (trial (block I F.covariance) 1 / trial (referenceGram (↥I) (s n)) 1) := by
    apply lt_of_lt_of_le _ h'
    unfold r at h₁
    rw [sub_pos]
    refine lt_of_lt_of_le ?_ h₁
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2*0.998^2)]
    linarith only [hh,hz]
  have hp := trial_pos ha (u := 1) (fun _ => le_rfl)
  have hp' := trial_pos hb (u := 1) (fun _ => le_rfl)
  rw [Real.log_div hp.ne' hp'.ne',sub_pos] at ht
  exact lt_of_not_ge fun h => ht.not_ge (Real.log_le_log hp h)

/-- The restricted small-weight branch produces an actual strict trial
against the regular Gram. No sign, curvature, or exchange oracle remains. -/
theorem restricted_small_trial (hw : ∀ i, (q:ℝ)*F.w i ≤ 0.001) (hq : 4 ≤ q) (hqn : q ≤ n)
    (hx : Restricted q 0.0001 F.signedEntry) (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ I : Finset ι, I.card = q ∧ trial (block I (regular n)) 1 < trial (block I F.covariance) 1 := by
  obtain ⟨I,Z,hi,hz,hs,hh⟩ := F.restricted_small_witness hw hq hx hn
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let m := 0.001/(q:ℝ)
  have hm (i : ι) : F.w i ≤ m := (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hw i)
  have he : (q:ℝ)*m ≤ 0.001 := le_of_eq (mul_div_cancel₀ _ hq'.ne')
  have hsn := (F.small_area_bounds hm hq he).2.1
  refine ⟨I,hi,F.small_trial (by omega) (by omega) ?_ hz hs hh ?_⟩
  · rw [hi]
    linarith only [mul_le_mul_of_nonneg_left hsn hq'.le,he,show 0 ≤ s n by unfold s; positivity]
  · intro v
    exact (le_abs_self _).trans ((hx I hi.le v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

end PachSelection.FacetWeights
