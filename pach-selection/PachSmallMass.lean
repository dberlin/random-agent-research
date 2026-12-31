module

public import PachFacetFourMargin
public import PachFacetSmall
public import PachSmallEnvelope

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant
variable {n : ℕ} (F : FacetWeights n)
variable {I : Finset (Fin (n+2))} {i j k l : Fin (n+2)}

lemma four_labels (hc : I.card = 4) : ∃ i j k l, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
    l ∉ ({i,j,k} : Finset (Fin (n+2))) ∧ I = {i,j,k,l} := by
  obtain ⟨l,J,hl,rfl,hc'⟩ := card_eq_succ.mp hc
  obtain ⟨k,K,hk,rfl,hc''⟩ := card_eq_succ.mp hc'
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc''
  simp only [mem_insert,mem_singleton,not_or] at hl hk
  exact ⟨i,j,k,l,hij,hk.1,hk.2,by simp [hl.1,hl.2.1,hl.2.2],by ext; simp; tauto⟩

lemma sum_four_by_two (hc : I.card = 4) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (g : Fin (n+2) → Fin (n+2) → ℝ) (h : ∀ i j, g i j = g j i) (hz : ∀ i, g i i = 0) :
    (∑ p ∈ I, ∑ q ∈ I, g p q)/2 = g i j+g i k+g j k+g i l+g j l+g k l := by
  have he : ({i,j,k,l} : Finset (Fin (n+2))) = I := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hl)))
    · simp [hc,hij,hik,hil,hjk,hjl,hkl]
  rw [← he]
  simp only [sum_insert (show i ∉ ({j,k,l} : Finset (Fin (n+2))) by simp [hij,hik,hil]),
    sum_insert (show j ∉ ({k,l} : Finset (Fin (n+2))) by simp [hjk,hjl]),
    sum_insert (show k ∉ ({l} : Finset (Fin (n+2))) by simp [hkl]),sum_singleton,hz,h j i,h k i,h k j,
    h l i,h l j,h l k]
  ring

lemma signed_four (hc : I.card = 4) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    F.S I = F.H i j+F.H i k+F.H j k+F.H i l+F.H j l+F.H k l ∧
    F.B I = max 0 (F.H i j)+max 0 (F.H i k)+max 0 (F.H j k)+max 0 (F.H i l)+
      max 0 (F.H j l)+max 0 (F.H k l) := by
  have h := sum_four_by_two hc hi hj hk hl hij hik hil hjk hjl hkl
  exact ⟨h F.H F.H_symm (by simp [H]), h (fun p q => max 0 (F.H p q))
    (fun p q => congrArg (max 0) (F.H_symm p q)) (by simp [H])⟩

lemma down_eq (x : ℝ) : down x = max 0 x - x := by
  unfold down
  rcases le_total 0 x with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h,sub_self]
  · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h,zero_sub]

lemma H_small (hm : F.M ≤ 0.051) (i j : Fin (n+2)) : F.H i j ≤ 0.051 := by
  by_cases h : i = j
  · rw [H,ite_eq_left h]; norm_num
  rw [H,ite_eq_right h]
  exact (sub_le_self _ (show 0 ≤ s n by unfold s; positivity)).trans ((edge_le F.x h).trans hm)

lemma negative_budget (hm : F.M ≤ 0.051) (hc : I.card = 4)
    (hS : 0.60 / (2.78 * 3) * F.B I < F.S I) : F.B I - F.S I ≤ 0.237 := by
  obtain ⟨i,j,k,l,hij,hki,hkj,hl,hI⟩ := four_labels hc
  obtain ⟨hli,hlj,hlk⟩ := (show l ≠ i ∧ l ≠ j ∧ l ≠ k by
    simpa only [mem_insert,mem_singleton,not_or] using hl)
  obtain ⟨he,hb⟩ := F.signed_four hc (i := i) (j := j) (k := k) (l := l)
    (by simp [hI]) (by simp [hI]) (by simp [hI]) (by simp [hI]) hij hki.symm hli.symm hkj.symm
    hlj.symm hlk.symm
  by_cases h : F.B I ≤ 0.255
  · norm_num at hS
    linarith
  have hmax (p q : Fin (n+2)) : max 0 (F.H p q) ≤ 0.051 := max_le (by norm_num) (F.H_small hm p q)
  have hm₁ := hmax i j
  have hm₂ := hmax i k
  have hm₃ := hmax j k
  have hm₄ := hmax i l
  have hm₅ := hmax j l
  have hm₆ := hmax k l
  have hp (x : ℝ) (h : 0 < max 0 x) : max 0 x = x := by
    rcases le_total x 0 with hx|hx
    · rw [max_eq_left hx] at h; exact (lt_irrefl _ h).elim
    · exact max_eq_right hx
  have hu₁ := hp (F.H i j) (by linarith)
  have hu₂ := hp (F.H i k) (by linarith)
  have hu₃ := hp (F.H j k) (by linarith)
  have hu₄ := hp (F.H i l) (by linarith)
  have hu₅ := hp (F.H j l) (by linarith)
  have hu₆ := hp (F.H k l) (by linarith)
  linarith

end PachSelection.FacetWeights
