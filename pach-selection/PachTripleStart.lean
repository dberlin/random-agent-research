module

public import PachFacetExtension

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The paper's `(N-4)/N` with `N=n+2` facets. -/
def tripleSlack (n : ℕ) : ℝ := 1-4/((n:ℝ)+2)

lemma tripleSlack_pos (hn : 3 ≤ n) : 0 < tripleSlack n := by
  unfold tripleSlack
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith [show (3:ℝ) ≤ n by exact_mod_cast hn]

lemma half_weight (hm : F.M ≤ 1) (i : ι) : F.w i ≤ 1/2 := by
  linarith only [F.weight_row i,mul_le_of_le_one_right (sub_nonneg.mpr (F.weight_lt i).le) hm]

/-- The global centered pair score dominates twice the largest weight
defect. This removes the need for a tie-breaking choice of the first index. -/
lemma score_twice (hm : F.M ≤ 1) {a : ℝ} (ha : 1 ≤ a) : 2*F.U ≤ F.P a := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty F.y
  have he : F.U = F.y i := hi
  refine le_trans (b := coeff a (F.w i)*F.U) (mul_le_mul_of_nonneg_right ?_ F.U_nonneg) ?_
  · rw [coeff,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr (F.weight_lt i))]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-2*F.w i by linarith [F.half_weight hm i])]
  · rw [he]
    exact F.start_at _ (by linarith) i

lemma score_nonflat (hm : F.M ≤ 1) {a : ℝ} (ha : 1 ≤ a)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) : 0 < F.P a := by
  rcases F.U_nonneg.eq_or_lt with hu|hu
  · obtain ⟨i,j,hij,hx⟩ := F.positive_edge hu.symm hn
    refine hx.trans_le ?_
    have h := edge_le (fun p q => F.H p q+a*(F.y p+F.y q)) hij
    simpa [P,y,F.uniform_of_U_zero hu.symm] using h
  · linarith only [F.score_twice hm ha,hu]

lemma triple_pair (hN : 3 ≤ n) (hm : F.M ≤ 1) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ i j, i ≠ j ∧
      0 < tripleSlack n * (F.x i j-s n) + (1+s n)*(F.w i+F.w j-2/((n:ℝ)+2)) ∧
      tripleSlack n * (2*F.U) ≤ tripleSlack n * (F.x i j-s n) +
        (1+s n)*(F.w i+F.w j-2/((n:ℝ)+2)) := by
  let a := 1/tripleSlack n
  have hL := tripleSlack_pos hN
  have ha : 1 ≤ a := by
    rw [show a = 1/tripleSlack n from rfl,le_div_iff₀ hL]
    unfold tripleSlack
    linarith [show 0 < 4/((n:ℝ)+2) by positivity]
  obtain ⟨i,j,hij,he⟩ := edge_attained (fun i j => F.H i j+a*(F.y i+F.y j))
  have hscore : tripleSlack n * F.P a = tripleSlack n * (F.x i j-s n) +
      (1+s n)*(F.w i+F.w j-2/((n:ℝ)+2)) := by
    rw [P,← he,H,ite_eq_right hij,mul_add,← mul_assoc,show tripleSlack n * a = 1 from
      mul_div_cancel₀ _ hL.ne']
    unfold y
    ring
  refine ⟨i,j,hij,?_⟩
  rw [← hscore]
  exact ⟨mul_pos hL (F.score_nonflat hm ha hn),mul_le_mul_of_nonneg_left (F.score_twice hm ha) hL.le⟩

/-- The weighted average over the remaining facets after fixing any pair. -/
lemma third_weighted (hN : 1 ≤ n) {i j : ι} (hij : i ≠ j) :
    F.w i + F.w j < 1 ∧ ∃ k, k ≠ i ∧ k ≠ j ∧
      (F.w i+F.w j)*(1-F.x i j)/(1-(F.w i+F.w j)) ≤ F.x i k+F.x j k := by
  let I : Finset ι := {i,j}
  have hc : I.card = 2 := by simp [I,hij]
  have hne : Iᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin,hc]; omega)
  have hsum : ∑ k ∈ Iᶜ, F.w k = 1-(F.w i+F.w j) := by
    rw [cut,F.mass]
    simp [I,hij]
  have hp : 0 < 1-(F.w i+F.w j) := hsum ▸ sum_pos (fun k _ => F.pos k) hne
  refine ⟨sub_pos.mp hp,?_⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image Iᶜ (fun k => F.x i k+F.x j k) hne
  have hnot := mem_compl.mp hk
  simp only [I,mem_insert,mem_singleton,not_or] at hnot
  refine ⟨k,hnot.1,hnot.2,?_⟩
  have h := sum_le_sum (s := Iᶜ) fun l hl => mul_le_mul_of_nonneg_left (hmax l hl) (F.pos l).le
  rw [← sum_mul,hsum] at h
  have he := F.outside_sum I
  rw [show (∑ p ∈ I, F.w p * (1-∑ q ∈ I.erase p, F.x p q)) =
      (F.w i+F.w j)*(1-F.x i j) by
    simp [I,hij,hij.symm,F.symm j i]; ring] at he
  rw [div_le_iff₀ hp,← he,mul_comm]
  simpa only [I,sum_insert (show i ∉ ({j} : Finset ι) by simp [hij]),sum_singleton] using h

end PachSelection.FacetWeights
