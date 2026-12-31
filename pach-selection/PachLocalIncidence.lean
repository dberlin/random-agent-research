module

public import PachOrthant

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset
variable {ι : Type} [DecidableEq ι] {A : ArrayOn ι}

/-- Twice the sum on unordered pairs, for arrays with vanishing diagonal. -/
def incidence (A : ArrayOn ι) (I : Finset ι) := ∑ i ∈ I, ∑ j ∈ I, A i j

lemma incidence_erase (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    {I : Finset ι} {i : ι} (hi : i ∈ I) :
    incidence A (I.erase i) = incidence A I - 2 * ∑ j ∈ I, A i j := by
  have hr (p : ι) : ∑ j ∈ I.erase i, A p j = (∑ j ∈ I, A p j) - A p i :=
    eq_sub_of_add_eq (sum_erase_add _ _ hi)
  have he : ∑ p ∈ I.erase i, A p i = ∑ p ∈ I, A i p := by
    simp only [hs _ i]
    rw [← sum_erase_add I (A i) hi,hd,add_zero]
  unfold incidence
  simp only [hr,sum_sub_distrib,he]
  linarith only [sum_erase_add I (fun p => ∑ j ∈ I, A p j) hi]

lemma incidence_sum_erase (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (I : Finset ι) :
    ∑ i ∈ I, incidence A (I.erase i) = ((I.card:ℝ)-2)*incidence A I := by
  rw [sum_congr rfl (fun _ hi => incidence_erase hs hd hi),sum_sub_distrib,sum_const,
    nsmul_eq_mul,← mul_sum]
  unfold incidence
  ring

/-- Nonpositive sums propagate upward by averaging deletions. -/
lemma incidence_up {q : ℕ} (hq : 2 ≤ q) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (h : ∀ I : Finset ι, I.card = q → incidence A I ≤ 0) (I : Finset ι) (hc : q ≤ I.card) :
    incidence A I ≤ 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases hc.eq_or_lt with he|he
    · exact h I he.symm
    have hpos : 0 < (I.card:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < I.card by omega))
    apply nonpos_of_mul_nonpos_right _ hpos
    rw [← incidence_sum_erase hs hd]
    exact sum_nonpos fun i hi => ih _ (erase_ssubset hi) (by rw [card_erase_of_mem hi]; omega)

lemma incidence_erase_zero {q : ℕ} (hq : 2 ≤ q) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (h : ∀ I : Finset ι, I.card = q → incidence A I ≤ 0) {I : Finset ι} (hc : q < I.card)
    (hz : incidence A I = 0) {i : ι} (hi : i ∈ I) : incidence A (I.erase i) = 0 := by
  have hu (j : ι) (hj : j ∈ I) : incidence A (I.erase j) ≤ 0 :=
    incidence_up hq hs hd h _ (by rw [card_erase_of_mem hj]; omega)
  by_contra he
  have hn := sum_neg' hu ⟨i,hi,lt_of_le_of_ne (hu i hi) he⟩
  rw [incidence_sum_erase hs hd,hz,mul_zero] at hn
  exact lt_irrefl _ hn

/-- A nonzero symmetric zero-diagonal array of nonnegative total mass has a
strictly positive `q`-set sum. Two successive deletions recover each entry. -/
theorem incidence_detect [Fintype ι] {q : ℕ} (hq : 2 ≤ q) (hn : q+2 ≤ Fintype.card ι)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (ht : 0 ≤ incidence A univ)
    (hne : ∃ i j, A i j ≠ 0) : ∃ I : Finset ι, I.card = q ∧ 0 < incidence A I := by
  by_contra! h
  have hz := le_antisymm (incidence_up hq hs hd h univ (by rw [card_univ]; omega)) ht
  have he (i : ι) := incidence_erase_zero hq hs hd h (by rw [card_univ]; omega) hz (mem_univ i)
  obtain ⟨i,j,hij⟩ := hne
  have hji : j ≠ i := by intro e; subst j; exact hij (hd i)
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hji,mem_univ j⟩
  have h₂ := incidence_erase_zero hq hs hd h (by rw [card_erase_of_mem (mem_univ i),card_univ]; omega)
    (he i) hj
  rw [incidence_erase hs hd hj,he i] at h₂
  have h₁ := he j
  rw [incidence_erase hs hd (mem_univ j),hz] at h₁
  apply hij
  rw [hs i j]
  linarith only [h₁,h₂,sum_erase_add univ (A j) (mem_univ i)]

end PachSelection.Orthant
