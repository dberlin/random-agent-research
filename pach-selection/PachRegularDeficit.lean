module

public import PachSchur
public import PachFacetSmall

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B : ArrayOn ι}

omit [DecidableEq ι] in
lemma positive_segment (ha : Positive I A) (hb : Positive I B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Positive I (segment A B t) := by
  refine ⟨segment_symm ha.1 hb.1 t, fun v hv => ?_⟩
  have he (i j : ι) : v i * segment A B t i j * v j =
      (1-t)*(v i * A i j * v j) + t*(v i * B i j * v j) := by unfold segment; ring
  simp only [he, sum_add_distrib, ← mul_sum]
  exact add_pos (mul_pos (sub_pos.mpr ht.2) (ha.2 v hv)) (mul_pos ht.1 (hb.2 v hv))

/-- Nonpositive off-diagonal entries are preserved under conditioning. -/
lemma conditional_nonpos (hp : Positive I A) (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    ∀ k ∈ rest I i j, ∀ l ∈ rest I i j, k ≠ l → conditional A i j k l ≤ 0 := by
  intro k hk l hl hkl
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  obtain ⟨hki,hkI⟩ := mem_erase.mp hk'
  obtain ⟨hlj,hl'⟩ := mem_erase.mp hl
  obtain ⟨hli,hlI⟩ := mem_erase.mp hl'
  apply sub_nonpos.mpr
  refine (hn k hkI l hlI hkl).trans ?_
  have hm := hn i hi j hj hne
  have hk₁ := hn k hkI i hi hki
  have hk₂ := hn k hkI j hj hkj
  apply div_nonneg _ (positive_pair_det hp hi hj hne).le
  exact add_nonneg
    (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (positive_diag_entry hp hj).le hk₁).trans
        (mul_nonneg_of_nonpos_of_nonpos hm hk₂))) (hn l hlI i hi hli))
    (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (positive_diag_entry hp hi).le hk₂).trans
        (mul_nonneg_of_nonpos_of_nonpos hm hk₁))) (hn l hlI j hj hlj))

lemma nonpos_ratio_le (hP : Plackett ι) (hp : Positive I A)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) : ratio I A ≤ 1 := by
  have hd : ∀ i ∈ I, 0 < A i i := fun i hi => positive_diag_entry hp hi
  have hcmp := probability_mono hP hp (positive_diagonal hd) (by simp [diag]) (by
    intro i hi j hj
    by_cases he : i = j
    · subst j; simp [diag]
    · simpa [diag, he] using hn i hi j hj he)
  rw [← ratio_diag I A hd]
  exact mul_le_mul_of_nonneg_left hcmp (by positivity)

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Finset Real Orthant
variable {n : ℕ}
local notation "ι" => Fin (n+2)

/-- Four-facet deficit, in the units of the moderate and large pair bounds. -/
def deficit (p : ℝ) := 8 * π * (1/16 - p)

theorem regular_deficit (hP : Plackett ι) (hN : 140 ≤ n+2) {I : Finset ι} (hc : I.card = 4) :
    deficit (regularAngle I) < 0.0432 := by
  have hs : 0 < s n := by unfold s; positivity
  have hs' : s n ≤ 1/139 := by
    unfold s
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 139 ≤ n+1 by omega))
  let R := regular n
  have hp : Positive I R := by
    have h := regular_cost I
    rw [hc, Nat.cast_ofNat] at h
    exact positive_of_cost (fun i _ j _ => regular_symm i j) (by change cost I (regular n) < 1; linarith)
  have hd : ∀ i ∈ I, 0 < R i i := by simp [R, regular]
  have hdiag (i : ι) : R i i = 1 := by simp [R, regular]
  obtain ⟨t, ht, he⟩ := plackett_mvt hP hp (positive_diagonal hd) (by simp [Orthant.diag])
  let A := Orthant.segment R (Orthant.diag R) t
  have hA : Positive I A := positive_segment hp (positive_diagonal hd) ht
  have ha (i : ι) : A i i = 1 := by simp [A, Orthant.segment, Orthant.diag, hdiag]
  have he' (i j : ι) (hne : i ≠ j) : A i j = -((1-t)*s n) := by
    simp [A, Orthant.segment, R, regular, Orthant.diag, hne]
  have hneg : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0 := by
    intro i _ j _ hij
    rw [he' i j hij]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ht.2.le) hs.le)
  have hf (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (hij : i ≠ j) :
      (Orthant.diag R i j - R i j) * factor I A i j < 0.0072 := by
    have h₁ := nonpos_ratio_le hP (conditional_positive hA hi hj hij)
      (conditional_nonpos hA hneg hi hj hij)
    have h₂ : 0.9999 < √(pairDet A i j) := by
      rw [lt_sqrt (by norm_num), pairDet, ha, ha, he' i j hij]
      have hbound : (1-t)*s n ≤ 1/139 := (mul_le_of_le_one_left hs.le (by linarith [ht.1])).trans hs'
      have sqle := mul_self_le_mul_self (mul_pos (sub_pos.mpr ht.2) hs).le hbound
      linarith only [sqle]
    have hdiff : Orthant.diag R i j - R i j = s n := by simp [Orthant.diag, R, regular, hij]
    rw [hdiff, factor, ite_eq_right hij, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith only [h₂, hs', mul_le_mul_of_nonneg_left h₁ hs.le]
  have hsum : edgeSum I R (Orthant.diag R) A < 0.0864 := by
    unfold edgeSum
    have hI : I.Nonempty := card_pos.mp (by omega)
    calc
      _ < ∑ _i ∈ I, (3:ℝ)*0.0072 := by
        apply sum_lt_sum_of_nonempty hI
        intro i hi
        rw [← sum_erase_add _ _ hi, show Orthant.diag R i i = R i i by simp [Orthant.diag], sub_self, zero_mul, add_zero]
        have hc' : (I.erase i).card = 3 := by rw [card_erase_of_mem hi, hc]
        have heq : (3:ℝ)*0.0072 = ∑ _j ∈ I.erase i, (0.0072:ℝ) := by simp [hc']
        rw [heq]
        exact sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun j hj =>
          hf i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]; norm_num
  rw [ratio_diag I R hd] at he
  have h := he.trans_lt hsum
  rw [ratio, hc] at h
  change 8 * π * (1/16 - probability I R) < 0.0432
  linarith only [h]

end PachSelection.FacetWeights
