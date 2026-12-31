module

public import PachFacetFour

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset

variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- Positive centered edges incident to `i`. -/
def star (I : Finset ι) (i : ι) := I.filter fun j => 0 < F.H i j

lemma star_bound (I : Finset ι) (hc : I.card = 4) (i : ι) (hi : i ∈ I) :
    (F.star I i).card ≤ 3 := by
  have hs : F.star I i ⊆ I.erase i := by
    intro j hj
    obtain ⟨hj, hpos⟩ := mem_filter.mp hj
    refine mem_erase.mpr ⟨?_, hj⟩
    intro he
    subst j
    simp [H] at hpos
  exact (card_le_card hs).trans (by rw [card_erase_of_mem hi, hc])

lemma star_bound_of_nonpos (I : Finset ι) (hc : I.card = 4) (i : ι) (hi : i ∈ I)
    (hj : ∃ j ∈ I, i ≠ j ∧ F.H i j ≤ 0) : (F.star I i).card ≤ 2 := by
  obtain ⟨j,hj,hij,hne⟩ := hj
  have hs : F.star I i ⊆ (I.erase i).erase j := by
    intro k hk
    obtain ⟨hk, hpos⟩ := mem_filter.mp hk
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hk⟩⟩
    · intro he; subst k; exact (not_lt_of_ge hne) hpos
    · intro he; subst k; simp [H] at hpos
  refine (card_le_card hs).trans ?_
  rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩), card_erase_of_mem hi, hc]

/-- Charge each positive edge to its two endpoint deficits below `P/3.66`.
The nonpositive constant left on each edge can simply be discarded. -/
lemma four_positive_mass (I : Finset ι) (hc : I.card = 4) (h : ℕ)
    (hd : ∀ i ∈ I, (F.star I i).card ≤ h)
    (hp : 0 ≤ F.P 2.78) (hu : 3.66 * F.U ≤ F.P 2.78) :
    F.B I ≤ 2.78 * h * (4 * (F.P 2.78 * 100 / 366) - F.Y I) := by
  let z (i : ι) := 2.78 * (F.P 2.78 * 100 / 366 - F.y i)
  have hz (i : ι) : 0 ≤ z i := by unfold z; linarith [F.y_le i]
  let g (i j : ι) := if 0 < F.H i j then z i else 0
  have hedge (i j : ι) : max 0 (F.H i j) ≤ g i j + g j i := by
    unfold g
    rw [F.H_symm j i]
    by_cases he : 0 < F.H i j
    · have hij : i ≠ j := by intro h'; subst j; simp [H] at he
      have hP : F.H i j + 2.78 * (F.y i + F.y j) ≤ F.P 2.78 :=
        edge_le (fun i j => F.H i j + 2.78*(F.y i+F.y j)) hij
      rw [ite_eq_left he, ite_eq_left he, max_eq_right he.le]
      unfold z
      linarith only [hp, hP]
    · rw [ite_eq_right he, ite_eq_right he, max_eq_left (not_lt.mp he), add_zero]
  have hr (i : ι) (hi : i ∈ I) : (∑ j ∈ I, g i j) ≤ h * z i := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i hi)) (hz i)
  have hh := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => hedge i j
  simp only [sum_add_distrib] at hh
  have hg : (∑ i ∈ I, ∑ j ∈ I, g j i) = ∑ i ∈ I, ∑ j ∈ I, g i j := sum_comm
  rw [hg] at hh
  have hsum := sum_le_sum hr
  rw [← mul_sum] at hsum
  have hz' : ∑ i ∈ I, z i = 2.78 * (4 * (F.P 2.78 * 100 / 366) - F.Y I) := by
    unfold z Y
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat]
  rw [hz'] at hsum
  unfold B
  linarith only [hh, hsum]

/-- Both margins used in the four-coordinate interpolation, for the same
chosen set. The second applies whenever the nonpositive edges cover it. -/
theorem four_selection (hN : 140 ≤ n+2) (hm : F.M ≤ 0.051)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ I : Finset ι, I.card = 4 ∧ 0 < F.B I ∧
      0.60 / (2.78 * 3) * F.B I < F.S I ∧
      ((∀ i ∈ I, ∃ j ∈ I, i ≠ j ∧ F.H i j ≤ 0) → 0.60 / (2.78 * 2) * F.B I < F.S I) := by
  obtain ⟨I, hc, hs, hpos⟩ := F.four_score hN hm hn
  obtain ⟨hp, _, hu⟩ := F.four_start hm hn
  unfold score at hs
  refine ⟨I, hc, hpos.trans_le (F.S_le_B I), ?_, ?_⟩
  · have h := F.four_positive_mass I hc 3 (F.star_bound I hc) hp.le hu
    norm_num at h
    linarith only [h, hs, hp]
  · intro hcov
    have h := F.four_positive_mass I hc 2
      (fun i hi => F.star_bound_of_nonpos I hc i hi (hcov i hi)) hp.le hu
    norm_num at h
    linarith only [h, hs, hp]

end PachSelection.FacetWeights
