module

public import PachFacetAverage
public import PachFacetMargin

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset

variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma four_start (hm : F.M ≤ 0.051) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    0 < F.P 2.78 ∧ F.P 2.78 ≤ 0.335 ∧ 3.66 * F.U ≤ F.P 2.78 := by
  have hc : 3.66 ≤ coeff 2.78 F.M := by
    rw [coeff, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 1-F.M)]
    linarith
  have hU := (mul_le_mul_of_nonneg_right hc F.U_nonneg).trans
    (F.start_bound _ (by norm_num) (by linarith))
  refine ⟨F.start_positive _ (by norm_num) (by linarith) (by linarith) hn, ?_, hU⟩
  have hs : 0 ≤ s n := by unfold s; positivity
  have hy (i : ι) : F.y i ≤ F.M := by
    rw [F.y_eq]
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (F.weight_lt i).le) hs)).trans (F.weight_le i)
  obtain ⟨i,j,hij,he⟩ := edge_attained (fun i j => F.H i j + 2.78*(F.y i+F.y j))
  have hx : F.x i j ≤ F.M := edge_le F.x hij
  unfold P
  rw [← he, H, ite_eq_right hij]
  linarith [hy i, hy j]

lemma average_refined (I : Finset ι) (b e z : ℝ) (hw : F.W I < 1)
    (hV : z * center n * F.Y I ≤ b * (F.V univ - F.V I) + 2.78*((I.card : ℝ)-2)*F.V I) :
    -e * F.Y I + ((3.78*F.W I + z*center n) * F.Y I - ((I.card : ℝ)-1)*F.W I*F.P 2.78) /
      (1-F.W I) ≤ F.average I b e := by
  have hd := sub_pos.mpr hw
  have he : F.average I b e = -e*F.Y I +
      (F.W I * F.Y I + b * (F.V univ - F.V I) - F.internal I)/(1-F.W I) := by
    unfold average
    field_simp
    ring
  rw [he]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [hV, F.internal_refined I 2.78]

/-- The special two extensions keep at least `0.67 P` after the final
weight charge. This is stronger here than the growing-codimension margin. -/
theorem four_score (hN : 140 ≤ n+2) (hm : F.M ≤ 0.051)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ I : Finset ι, I.card = 4 ∧ 0.67 * F.P 2.78 ≤ F.score 0.60 I ∧ 0 < F.S I := by
  obtain ⟨hp, hp', hu⟩ := F.four_start hm hn
  have hL : 0 ≤ center n := by unfold center; positivity
  have hL' : center n ≤ 1/140 := by
    unfold center
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hs : 0 ≤ s n := by unfold s; positivity
  obtain ⟨I, hI, hI'⟩ := F.pair_start 2.78
  have hcI : (I.card : ℝ) = 2 := by exact_mod_cast hI
  have hwI : F.W I ≤ 0.153 := by
    have h := F.W_bound I
    rw [hcI] at h
    linarith
  have hYI := F.Y_W I
  have hyI := F.positive_parts I
  rw [hcI] at hYI hyI
  have hI₁ := refined_loss (r := 2) (e := 0.08) (b := -1.70) (z := 0.09)
    (by norm_num) hL hL' hwI hu (show F.Y I ≤ 2*F.U by linarith [F.D_nonneg I])
    hp.le hp' (by norm_num) hs hYI (by norm_num) (by norm_num) (by norm_num)
  have hI₂ := F.average_refined I 1.70 0.08 (-1.70) (by linarith) (by
    rw [hcI]
    linarith only [(F.V_range I).2])
  rw [hcI] at hI₂
  obtain ⟨j,hj,_,hstep⟩ := F.maximizing_step I 1.70 0.08 (by linarith)
  let J := insert j I
  have hJ : J.card = 3 := by rw [show J = insert j I from rfl, card_insert_of_notMem hj, hI]
  have hJ' : 0.91 * F.P 2.78 ≤ F.score 1.70 J := by
    rw [show (1.70:ℝ)+1+0.08 = 2.78 by norm_num, hI'] at hstep
    change 0.91 * F.P 2.78 ≤ F.score 1.70 (insert j I)
    linarith only [hI₁,hI₂,hstep]
  have hcJ : (J.card : ℝ) = 3 := by exact_mod_cast hJ
  have hwJ : F.W J ≤ 0.153 := by
    have h := F.W_bound J
    rw [hcJ] at h
    linarith
  have hYJ := F.Y_W J
  have hyJ := F.positive_parts J
  rw [hcJ] at hYJ hyJ
  have hJ₁ := refined_loss (r := 3) (e := 0.10) (b := 2.18) (z := 0.24)
    (by norm_num) hL hL' hwJ hu (show F.Y J ≤ 3*F.U by linarith [F.D_nonneg J])
    hp.le hp' (by norm_num) hs hYJ (by norm_num) (by norm_num) (by norm_num)
  have hJ₂ := F.average_refined J 0.60 0.10 2.18 (by linarith) (by
    rw [hcJ]
    linarith only [(F.V_range J).1, F.V_nonneg])
  rw [hcJ] at hJ₂
  obtain ⟨k,hk,_,hstep'⟩ := F.maximizing_step J 0.60 0.10 (by linarith)
  rw [show (0.60:ℝ)+1+0.10 = 1.70 by norm_num] at hstep'
  have hscore : 0.67 * F.P 2.78 ≤ F.score 0.60 (insert k J) := by
    linarith only [hJ₁, hJ₂, hstep', hJ']
  have hK : (insert k J).card = 4 := by rw [card_insert_of_notMem hk, hJ]
  refine ⟨insert k J, hK, hscore, ?_⟩
  have hyK := F.positive_parts (insert k J)
  rw [hK, Nat.cast_ofNat] at hyK
  unfold score at hscore
  linarith only [hyK, F.D_nonneg (insert k J), hp, hu, hscore]

end PachSelection.FacetWeights
