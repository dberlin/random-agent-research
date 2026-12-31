module

public import PachFacetChoice

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights

open Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The total weighted incident sum outside a set. The diagonal `x i i` plays
no role, even when the data were not defined from actual normals. -/
lemma outside_sum (I : Finset ι) :
    ∑ j ∈ Iᶜ, F.w j * (∑ i ∈ I, F.x i j) =
      ∑ i ∈ I, F.w i * (1 - ∑ j ∈ I.erase i, F.x i j) := by
  simp only [mul_sum, mul_sub, mul_one, sum_sub_distrib]
  rw [sum_comm, eq_sub_iff_add_eq]
  have he : ∑ i ∈ I, ∑ j ∈ I.erase i, F.w i * F.x i j =
      ∑ i ∈ I, ∑ j ∈ I.erase i, F.w j * F.x i j := by
    have h (f : ι → ι → ℝ) : (∑ i ∈ I, ∑ j ∈ I.erase i, f i j) =
        ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else f i j := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_erase_add I (fun j => if i = j then 0 else f i j) hi, ite_eq_left (rfl : i = i),
        add_zero]
      exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj).symm).symm
    rw [h, h, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij, F.symm j i]
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hd : Disjoint Iᶜ (I.erase i) := disjoint_compl_left.mono_right (erase_subset i I)
  have heq : Iᶜ ∪ I.erase i = univ.erase i := by
    ext j
    simp only [mem_union, mem_compl, mem_erase, mem_univ, and_true]
    grind
  rw [← sum_union hd, heq, F.dependence]

/-- If `(r-1) M ≤ 1`, the selected set can be extended by a vertex with
nonnegative incident sum. -/
theorem extend_nonnegative (I : Finset ι) (hc : I.card < n+2)
    (hm : ((I.card : ℝ)-1)*F.M ≤ 1) : ∃ j ∉ I, 0 ≤ ∑ i ∈ I, F.x i j := by
  have hpos : 0 ≤ ∑ j ∈ Iᶜ, F.w j * (∑ i ∈ I, F.x i j) := by
    rw [F.outside_sum]
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (F.pos i).le
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ _j ∈ I.erase i, F.M := sum_le_sum fun _ hj => edge_le F.x (ne_of_mem_erase hj).symm
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
          Nat.cast_one]
        exact hm
  have hne : Iᶜ.Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin]; omega)
  by_contra! h
  exact hpos.not_gt (sum_neg (fun j hj => mul_neg_of_pos_of_neg (F.pos j) (h j (mem_compl.mp hj))) hne)

/-- Maximizing pair and third point, ordered so the two new correlations
satisfy the parameter constraints in the four-coordinate argument. -/
theorem selected_triangle (hn : 1 ≤ n) (hm : F.M ≤ 1) :
    ∃ i j k : ι, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F.x i j = F.M ∧ |F.x j k| ≤ F.x i k := by
  obtain ⟨i,j,hij,he⟩ := edge_attained F.x
  have hc : ({i,j} : Finset ι).card = 2 := by simp [hij]
  obtain ⟨k,hk,hs⟩ := F.extend_nonnegative {i,j} (by omega) (by rw [hc]; norm_num; exact hm)
  simp only [mem_insert, mem_singleton, not_or] at hk
  rw [sum_insert (by simp [hij]), sum_singleton] at hs
  rcases le_total (F.x j k) (F.x i k) with h | h
  · exact ⟨i,j,k,hij,hk.1,hk.2,he,abs_le.mpr ⟨by linarith,h⟩⟩
  · exact ⟨j,i,k,hij.symm,hk.2,hk.1,(F.symm j i).trans he,abs_le.mpr ⟨by linarith,h⟩⟩

/-- The incidence constraints for the moderate-pair reduction. -/
theorem selected_star (hn : 2 ≤ n) (hm : F.M ≤ 0.275) :
    ∃ i j k l : ι, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ∉ ({i,j,k} : Finset ι) ∧
      F.x i j = F.M ∧ |F.x j k| ≤ F.x i k ∧ 0 ≤ F.x i l + F.x j l + F.x k l := by
  obtain ⟨i,j,k,hij,hki,hkj,he,habs⟩ := F.selected_triangle (by omega) (by linarith)
  have hc : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hki.symm,hkj.symm]
  obtain ⟨l,hl,hs⟩ := F.extend_nonnegative {i,j,k} (by omega) (by rw [hc, Nat.cast_ofNat]; linarith)
  refine ⟨i,j,k,l,hij,hki,hkj,hl,he,habs,?_⟩
  simpa [hij,hki.symm,hkj.symm,add_assoc] using hs

end PachSelection.FacetWeights
