module

public import FaceSelectorGain
public import FaceSelectorSample

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Four
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma Four.enumerate {I : Finset ι} (hc : I.card = 4) :
    ∃ i j k l : ι, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ∉ ({i,j,k} : Finset ι) ∧ I = {i,j,k,l} := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have h₁ : (I.erase i).card = 3 := by rw [card_erase_of_mem hi,hc]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (I.erase i).card by omega)
  have h₂ : ((I.erase i).erase j).card = 2 := by rw [card_erase_of_mem hj,h₁]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((I.erase i).erase j).card by omega)
  have h₃ : (((I.erase i).erase j).erase k).card = 1 := by rw [card_erase_of_mem hk,h₂]
  obtain ⟨l,hl⟩ := card_eq_one.mp h₃
  have hl' : l ∈ ((I.erase i).erase j).erase k := by rw [hl]; simp
  have he : I = {i,j,k,l} := by rw [← hl,insert_erase hk,insert_erase hj,insert_erase hi]
  simp only [mem_erase] at hj hk hl'
  exact ⟨i,j,k,l,hj.1.symm,hk.2.1,hk.1,by simp [hl'.1,hl'.2.1,hl'.2.2.1],he⟩

lemma four_sums {i j k l : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) :
    F.S {i,j,k,l} = F.rawFour i j k l - 6*s n ∧
    F.Y {i,j,k,l} = F.y i+F.y j+F.y k+F.y l := by
  simp only [mem_insert, mem_singleton, not_or] at hl
  have hsum (g : ι → ℝ) : (∑ p ∈ ({i,j,k,l} : Finset ι), g p) =
      g i + (g j + (g k + g l)) := by
    rw [sum_insert (by simp [hij,hki.symm,Ne.symm hl.1]),
      sum_insert (by simp [hkj.symm,Ne.symm hl.2.1]),sum_insert (by simp [Ne.symm hl.2.2]),
      sum_singleton]
  constructor
  · simp only [S,hsum,F.H_symm j i,F.H_symm k i,F.H_symm k j,F.H_symm l i,
      F.H_symm l j,F.H_symm l k]
    simp only [H,ite_true,ite_eq_right hij,ite_eq_right hki.symm,ite_eq_right hkj.symm,
      ite_eq_right (Ne.symm hl.1),ite_eq_right (Ne.symm hl.2.1),ite_eq_right (Ne.symm hl.2.2),rawFour]
    ring
  · rw [Y,hsum]; ring

/-- A four-set passing the disphenoid test. The other two entries of each
opposite pair can have either sign. -/
def Passes (i j k l : ι) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 5.16*s n ∧ 6*s n + 0.53*t < F.rawFour i j k l ∧
    F.x i j + F.x k l ≤ 2*(s n+t) ∧ F.x i k + F.x j l ≤ 2*(s n+t) ∧
    F.x i l + F.x j k ≤ 2*(s n+t)

lemma opposite_bound {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) {a Y : ℝ}
    (hy : Y = F.y i+F.y j+F.y k+F.y l) (hm : F.M ≤ 6.16*s n) :
    F.x i j + F.x k l ≤ 2*(s n + min (F.P a - a*Y/2) (5.16*s n)) := by
  have he (i j : ι) (hne : i ≠ j) : F.x i j - s n + a*(F.y i+F.y j) ≤ F.P a := by
    rw [← show F.H i j = F.x i j - s n from ite_eq_right hne]
    exact edge_le (fun p q => F.H p q+a*(F.y p+F.y q)) hne
  rw [hy]
  rcases min_choice (F.P a - a*(F.y i+F.y j+F.y k+F.y l)/2) (5.16*s n) with h | h
  · rw [h]
    linarith only [he i j hij,he k l hkl]
  · rw [h]
    have hi : F.x i j ≤ F.M := edge_le F.x hij
    have hk : F.x k l ≤ F.M := edge_le F.x hkl
    linarith only [hi,hk,hm]

/-- The complete weighted selector: no four-sum cap is needed as an input.
A violation itself passes the angular test with the maximal radius. -/
theorem four_selector_26 (hN : 26 ≤ n+2) (hm : F.M ≤ 6.16*s n)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ i j k l : ι, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ∉ ({i,j,k} : Finset ι) ∧ F.Passes i j k l := by
  by_cases hcap : ∀ i j k l : ι, i ≠ j → k ≠ i → k ≠ j → l ∉ ({i,j,k} : Finset ι) →
      F.rawFour i j k l ≤ cap (s n)
  · let v := (n:ℝ)+2
    have hv : 26 ≤ v := by unfold v; exact_mod_cast hN
    have hs : s n ≤ 0.04 := by
      unfold s
      have hv' : 25 ≤ (n:ℝ)+1 := by unfold v at hv; linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have ha := (coeffs hv).1
    have hm' : F.M < 1 := by linarith
    have hcoef : 0 < coeff (pair v) F.M := by
      rw [coeff,← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ (sub_pos.mpr hm')]
      linarith only [mul_nonneg (show 0 ≤ pair v by linarith) (show 0 ≤ 1-2*F.M by linarith)]
    have hp := F.start_positive _ ha hm' hcoef hn
    obtain ⟨I,hI,hscore⟩ := F.score_from_budget hN hm hp (F.pair_budget_of_cap hN hm hcap)
    obtain ⟨i,j,k,l,hij,hki,hkj,hl,rfl⟩ := Four.enumerate hI
    let Y := F.Y {i,j,k,l}
    let t := min (F.P (pair v) - pair v*Y/2) (5.16*s n)
    have hsum := F.four_sums hij hki hkj hl
    have hl' := hl
    simp only [mem_insert,mem_singleton,not_or] at hl'
    have h₁ := F.opposite_bound (a := pair v) hij (Ne.symm hl'.2.2) hsum.2 hm
    have h₂ := F.opposite_bound (Y := Y) (a := pair v) hki.symm (Ne.symm hl'.2.1)
      (by unfold Y; rw [hsum.2]; ring) hm
    have h₃ := F.opposite_bound (Y := Y) (a := pair v) (Ne.symm hl'.1) hkj.symm
      (by unfold Y; rw [hsum.2]; ring) hm
    have h₄ : 6*s n + 0.53*t < F.rawFour i j k l := by
      change 0.534 * F.P (pair v) ≤ F.S {i,j,k,l} + (0.265 * pair v)*Y at hscore
      have ht : t ≤ F.P (pair v) - pair v*Y/2 := min_le_left _ _
      linarith only [ht,hscore,hsum.1,hp]
    refine ⟨i,j,k,l,hij,hki,hkj,hl,t,?_,min_le_right _ _,h₄,h₁,h₂,h₃⟩
    change F.x i j + F.x k l ≤ 2*(s n+t) at h₁
    change F.x i k + F.x j l ≤ 2*(s n+t) at h₂
    change F.x i l + F.x j k ≤ 2*(s n+t) at h₃
    unfold rawFour at h₄
    linarith only [h₁,h₂,h₃,h₄]
  · push Not at hcap
    obtain ⟨i,j,k,l,hij,hki,hkj,hl,h⟩ := hcap
    refine ⟨i,j,k,l,hij,hki,hkj,hl,5.16*s n,by unfold s; positivity,le_rfl,?_,?_,?_,?_⟩
    · unfold cap at h; linarith only [h]
    all_goals
      simp only [mem_insert,mem_singleton,not_or] at hl
      have he (i j : ι) (h : i ≠ j) : F.x i j ≤ 6.16*s n := (edge_le F.x h).trans hm
    · linarith only [he i j hij,he k l (Ne.symm hl.2.2)]
    · linarith only [he i k hki.symm,he j l (Ne.symm hl.2.1)]
    · linarith only [he i l (Ne.symm hl.1),he j k hkj.symm]

end PachSelection.FacetWeights
