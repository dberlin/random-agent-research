module

public import FacePositiveRows
public import FaceTerminalMaximum
public import FaceSignCovariance

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma signed_dependence (i : ι) : (∑ j, F.w j * F.signedEntry i j) = F.w i := by
  rw [← sum_erase_add _ _ (mem_univ i),show F.signedEntry i i = 0 by simp [signedEntry],mul_zero,add_zero]
  refine Eq.trans ?_ (F.dependence i)
  exact sum_congr rfl fun j hj => by rw [signedEntry,ite_eq_right (ne_of_mem_erase hj).symm]

lemma positive_part_card (hr : F.PositiveRows q) {I : Finset ι} (hI : I.card = q)
    {i : ι} (hi : i ∈ I) : (∑ j ∈ I, max 0 (F.signedEntry i j)) ≤ 1/2000 := by
  have h := hr i (I.erase i) (notMem_erase _ _) ((card_erase_add_one hi).trans hI)
  rw [← sum_erase_add _ _ hi,show F.signedEntry i i = 0 by simp [signedEntry],max_self,add_zero]
  refine le_trans (sum_le_sum ?_) h
  intro j hj; rw [signedEntry,ite_eq_right (ne_of_mem_erase hj).symm]

/-- Average over the complement of the surviving set, including the deleted
index itself. This absorbs its diagonal correction into the denominator. -/
lemma replacement_nonnegative (hr : F.PositiveRows q) {I : Finset ι} (hI : I.card = q)
    (i : ι) : ∃ j ∉ I.erase i, 0 ≤ ∑ k ∈ I.erase i, F.signedEntry k j := by
  let J := I.erase i
  have hj : J ⊆ I := erase_subset _ _
  have hsum : (∑ j ∈ J, ∑ k ∈ J, F.w j*F.signedEntry k j) ≤ ∑ j ∈ J, F.w j := by
    refine sum_le_sum fun j h => ?_
    rw [← mul_sum]
    have e : (∑ k ∈ J, F.signedEntry k j) ≤ 1 := calc
      _ ≤ ∑ k ∈ J, max 0 (F.signedEntry j k) := sum_le_sum fun k _ =>
        (F.signed_symm k j).trans_le (le_max_right _ _)
      _ ≤ ∑ k ∈ I, max 0 (F.signedEntry j k) :=
        sum_le_sum_of_subset_of_nonneg hj fun _ _ _ => le_max_left _ _
      _ ≤ 1 := (F.positive_part_card hr hI (hj h)).trans (by norm_num)
    exact mul_le_of_le_one_right (F.pos j).le e
  have hpos : 0 ≤ ∑ j ∈ Jᶜ, F.w j * (∑ k ∈ J, F.signedEntry k j) := by
    rw [cut]
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := J)]
    simp only [F.signed_dependence]
    exact sub_nonneg.mpr hsum
  by_contra! h
  have hne : Jᶜ.Nonempty := ⟨i,mem_compl.mpr (notMem_erase _ _)⟩
  exact hpos.not_gt (sum_neg (fun j hj' => mul_neg_of_pos_of_neg (F.pos j)
    (h j (mem_compl.mp hj'))) hne)

lemma positive_exchange_bound (hr : F.PositiveRows q) (hq : 4 ≤ q) {I : Finset ι} (hI : I.card = q)
    (hm : ∀ J : Finset ι, J.card = q → F.score (q/8) J ≤ F.score (q/8) I)
    (hw : ∀ i, (q:ℝ)*F.w i ≤ 0.001) {i : ι} (hi : i ∈ I) :
    -0.00015 ≤ ∑ k ∈ I, F.signedEntry i k := by
  obtain ⟨j,hj,hpos⟩ := F.replacement_nonnegative hr hI i
  let J := I.erase i
  have h (l : ι) (hl : l ∉ J) :
      F.score (q/8) (insert l J) - F.score ((q:ℝ)/8+1+0) J =
        (∑ k ∈ J, F.signedEntry k l) - J.card*s n + (q:ℝ)/8*F.y l - (1+0)*F.Y J := by
    have he (k : ι) (hk : k ∈ J) : F.H k l = F.signedEntry k l - s n := by
      have hkl : k ≠ l := fun e => hl (e ▸ hk)
      rw [H,signedEntry,ite_eq_right hkl,ite_eq_right hkl]
    rw [F.score_insert J l hl (q/8) 0,sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hh := h i (notMem_erase _ _)
  rw [show insert i J = I from insert_erase hi] at hh
  have hcard : (insert j J).card = q := by rw [card_insert_of_notMem hj]; exact (card_erase_add_one hi).trans hI
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hy : (q:ℝ)/8*(F.y i-F.y j) ≤ 0.00015 := by
    have hs : 1+s n ≤ 1.2 := by
      have hm' := F.mass
      have hh' := sum_le_sum (s := univ) fun l _ => hw l
      rw [← mul_sum,hm',mul_one,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh'
      push_cast at hh'
      have hsn : s n ≤ 0.2 := by
        rw [s,div_le_iff₀ (by positivity)]
        linarith only [hh',hq']
      linarith only [hsn]
    have h₀ : 0 ≤ s n := by unfold s; positivity
    have h₁ : (q:ℝ)*(F.w i-F.w j) ≤ 0.001 := by
      linarith only [hw i,mul_nonneg (Nat.cast_nonneg q) (F.pos j).le]
    unfold y
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+s n by positivity),hs]
  rw [← sum_erase_add _ _ hi,show F.signedEntry i i = 0 by simp [signedEntry],add_zero,
    show (∑ k ∈ I.erase i, F.signedEntry i k) = ∑ k ∈ J, F.signedEntry k i from
      sum_congr rfl fun k _ => F.signed_symm i k]
  change 0 ≤ ∑ k ∈ J, F.signedEntry k j at hpos
  linarith only [hm _ hcard,h j hj,hh,hy,hpos]

lemma positive_exchange_abs (hr : F.PositiveRows q) (hq : 4 ≤ q) {I : Finset ι} (hI : I.card = q)
    (hm : ∀ J : Finset ι, J.card = q → F.score (q/8) J ≤ F.score (q/8) I)
    (hw : ∀ i, (q:ℝ)*F.w i ≤ 0.001) (i : ι) (hi : i ∈ I) :
    (∑ j ∈ I, |F.signedEntry i j|) ≤ 0.0012 := by
  have h (x : ℝ) : |x| = 2*max 0 x-x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_nonpos h,max_eq_left h]; ring
  simp only [h,sum_sub_distrib,← mul_sum]
  linarith only [F.positive_part_card hr hI hi,F.positive_exchange_bound hr hq hI hm hw hi]

end PachSelection.FacetWeights
