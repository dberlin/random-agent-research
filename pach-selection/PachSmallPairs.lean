module

public import PachSmallMass

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} {i j k l : Fin (n+2)}

def covered (I : Finset ι) := ∀ i ∈ I, ∃ j ∈ I, i ≠ j ∧ F.H i j ≤ 0

def chargeRate (I : Finset ι) : ℝ := by
  classical
  exact if F.covered I then 0.05925 else 0

lemma cover_pair (hc : I.card = 4) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ha : F.H i j ≤ 0) (hb : F.H k l ≤ 0) : F.covered I := by
  have he : ({i,j,k,l} : Finset ι) = I := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hl)))
    · simp [hc,hij,hik,hil,hjk,hjl,hkl]
  intro p hp
  rw [← he] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨_,hj,hij,ha⟩
  · exact ⟨_,hi,hij.symm,(F.H_symm _ _).trans_le ha⟩
  · exact ⟨_,hl,hkl,hb⟩
  · exact ⟨_,hk,hkl.symm,(F.H_symm _ _).trans_le hb⟩

lemma opposite_charge (hm : F.M ≤ 0.051) (hc : I.card = 4) (hn : F.B I - F.S I ≤ 0.237)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    F.H i j * F.H k l ≤ 0.0255*(max 0 (F.H i j)+max 0 (F.H k l)) +
      F.chargeRate I * (down (F.H i j)+down (F.H k l)) := by
  have ha := F.H_small hm i j
  have hb := F.H_small hm k l
  have hr : 0 ≤ F.chargeRate I := by unfold chargeRate; split <;> norm_num
  have hu := mul_nonneg hr (add_nonneg (down_nonneg (F.H i j)) (down_nonneg (F.H k l)))
  rcases le_total (F.H i j) 0 with hx|hx <;> rcases le_total (F.H k l) 0 with hy|hy
  · have hcov := F.cover_pair hc hi hj hk hl hij hik hil hjk hjl hkl hx hy
    obtain ⟨hS,hB⟩ := F.signed_four hc hi hj hk hl hij hik hil hjk hjl hkl
    have hsum : -(F.H i j + F.H k l) ≤ 0.237 := by
      linarith only [hn,hS,hB,le_max_left 0 (F.H i j),le_max_left 0 (F.H k l),
        le_max_right 0 (F.H i k),le_max_right 0 (F.H j k),le_max_right 0 (F.H i l),le_max_right 0 (F.H j l)]
    rw [chargeRate,ite_eq_left hcov,down_eq,down_eq,max_eq_left hx,max_eq_left hy]
    linarith only [sq_nonneg (F.H i j-F.H k l),mul_le_mul_of_nonneg_right hsum
      (show 0 ≤ -(F.H i j + F.H k l) by linarith)]
  · linarith only [hu,mul_nonpos_of_nonpos_of_nonneg hx hy,le_max_left 0 (F.H i j),le_max_left 0 (F.H k l)]
  · linarith only [hu,mul_nonpos_of_nonneg_of_nonpos hx hy,le_max_left 0 (F.H i j),le_max_left 0 (F.H k l)]
  · linarith only [hu,le_max_right 0 (F.H i j),le_max_right 0 (F.H k l),
      mul_le_mul_of_nonneg_left ha hy,mul_le_mul_of_nonneg_left hb hx]

lemma small_gap (hN : 140 ≤ n+2) (hB : 0 < F.B I)
    (hS : 0.60 / (2.78 * 3) * F.B I < F.S I)
    (hC : F.covered I → 0.60 / (2.78 * 2) * F.B I < F.S I) :
    0 < (1-2/π*s n)*F.S I - 2/π*((0.0255+F.chargeRate I)*F.B I) - 0.052*F.B I := by
  have hs : s n ≤ 1/139 := by
    unfold s
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact_mod_cast (show 139 ≤ n+1 by omega)
  have hs₀ : 0 ≤ s n := by unfold s; positivity
  have hs₁ := mul_le_mul two_pi_upper hs hs₀ (by norm_num)
  have hS₀ : 0 ≤ F.S I := (show 0 ≤ 0.60 / (2.78 * 3) * F.B I by positivity).trans hS.le
  have h₁ := mul_le_mul_of_nonneg_right hs₁ hS₀
  have hr : 0 ≤ F.chargeRate I := by unfold chargeRate; split <;> norm_num
  have h₂ := mul_le_mul_of_nonneg_right two_pi_upper (show 0 ≤ (0.0255+F.chargeRate I)*F.B I by positivity)
  unfold chargeRate at h₂ ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at h₂
    have hh := hC h
    norm_num at hh
    linarith only [h₁,h₂,hh,hB]
  · rename_i h
    rw [ite_eq_right h] at h₂
    norm_num at hS
    linarith only [h₁,h₂,hS,hB]

end PachSelection.FacetWeights
