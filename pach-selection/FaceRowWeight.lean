module

public import FaceNonobtuse

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma rows_of_max (hq : 4 ≤ q) (hm : F.M ≤ 1/(2000*((q:ℝ)-1))) :
    F.PositiveRows q := by
  intro i J hi hc
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hc' : (J.card:ℝ)+1 = q := by exact_mod_cast hc
  have hsum : (∑ j ∈ J, max 0 (F.x i j)) ≤ ∑ _j ∈ J, F.M := by
    refine sum_le_sum fun j hj => max_le F.M_pos.le (edge_le F.x ?_)
    rintro rfl
    exact hi hj
  rw [sum_const,nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg J.card)).trans ?_)
  have hq₀ : 0 < (q:ℝ)-1 := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A bad tail after discarding `q-1` partners would violate the row test
already on those partners. No order on the indices is required. -/
lemma row_threshold (hq : 4 ≤ q) (hqn : q ≤ n) (h : F.PositiveRows q) (i : ι) :
    ∃ J : Finset ι, J ⊆ univ.erase i ∧ J.card+1=q ∧
      ∀ j ∈ univ.erase i, j ∉ J → F.x i j ≤ 1/(2000*((q:ℝ)-1)) := by
  let u := 1/(2000*((q:ℝ)-1))
  let H := (univ.erase i).filter fun j => u < F.x i j
  have hsub : H ⊆ univ.erase i := filter_subset _ _
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ)-1 := by linarith
  have hh : H.card ≤ q-1 := by
    by_contra! hg
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq hg.le
    have hi : i ∉ J := fun hi => (notMem_erase _ _) (hsub (hJ hi))
    have h₁ := h i J hi (by omega)
    have h₂ : (∑ _j ∈ J, u) < ∑ j ∈ J, max 0 (F.x i j) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro j hj
      exact (mem_filter.mp (hJ hj)).2.trans_le (le_max_right _ _)
    have h₃ : (∑ _j ∈ J, u) = 1/2000 := by
      rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
      unfold u
      field_simp
    exact h₂.not_ge (h₁.trans_eq h₃.symm)
  obtain ⟨J,hJ,hs,hc⟩ := exists_subsuperset_card_eq hsub hh
    (show q-1 ≤ (univ.erase i).card by simp; omega)
  refine ⟨J,hs,by omega,fun j hj hn => ?_⟩
  exact le_of_not_gt fun hgt => hn (hJ (mem_filter.mpr ⟨hj,hgt⟩))

/-- Positive-row control implies the small-weight regime, uniformly in
all the negative entries of the signed Gram. -/
theorem weight_of_rows (hq : 4 ≤ q) (hqn : q ≤ n) (h : F.PositiveRows q) :
    ∀ i, (q:ℝ)*F.w i ≤ 0.001 := by
  obtain ⟨k,_,hmax⟩ := exists_max_image univ F.w univ_nonempty
  obtain ⟨J,hJ,hc,ht⟩ := F.row_threshold hq hqn h k
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ)-1 := by linarith
  let u := 1/(2000*((q:ℝ)-1))
  have hu : 0 < u := by unfold u; positivity
  have hb : (∑ j ∈ J, F.w j * F.x k j) ≤ F.w k * (1/2000) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h k J (fun hk => (notMem_erase _ _) (hJ hk)) hc) (F.pos k).le)
    rw [mul_sum]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (le_max_right _ _) (F.pos j).le).trans
      (mul_le_mul_of_nonneg_right (hmax j (mem_univ _)) (le_max_left _ _))
  have hl : (∑ j ∈ univ.erase k \ J, F.w j * F.x k j) ≤ u := by
    calc
      _ ≤ ∑ j ∈ univ.erase k \ J, F.w j * u := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (ht j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2) (F.pos j).le
      _ ≤ ∑ j, F.w j * u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (F.pos j).le hu.le)
      _ = _ := by rw [← sum_mul,F.mass,one_mul]
  have hk : F.w k ≤ u + F.w k * (1/2000) := by
    have he := add_le_add hl hb
    rw [sum_sdiff hJ,F.dependence] at he
    linarith only [he]
  have ht' : (q:ℝ)*u ≤ 1/1500 := by
    unfold u
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  intro i
  refine (mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) (Nat.cast_nonneg q)).trans ?_
  linarith only [ht',mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg q)]

end PachSelection.FacetWeights
