module

public import FaceNonobtuse
public import FaceSignedBlocks

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma largest_row_part (hq : 4 ≤ q) (hqn : q ≤ n) (hr : F.PositiveRows q) (i : ι) :
    ∃ J : Finset ι, J ⊆ univ.erase i ∧ (∑ j ∈ J, max 0 (F.x i j)) ≤ 1/2000 ∧
      ∀ j ∈ (univ.erase i) \ J, F.x i j ≤ (1/2000)/((q:ℝ)-1) := by
  let U := (univ.erase i)
  let S := fun j => max 0 (F.x i j)
  have hu : q-1 ≤ U.card := by simp [U]; omega
  obtain ⟨K,hK,hk⟩ := exists_subset_card_eq hu
  obtain ⟨J,hJ,hm⟩ := exists_max_image (U.powersetCard (q-1)) (fun J => ∑ j ∈ J, S j)
    ⟨K,mem_powersetCard.mpr ⟨hK,hk⟩⟩
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hJ
  have hpos : i ∉ J := fun h => (mem_erase.mp (hsub h)).1 rfl
  have hsum := hr i J hpos (by omega)
  refine ⟨J,hsub,hsum,?_⟩
  intro j hj
  obtain ⟨hju,hj'⟩ := mem_sdiff.mp hj
  have hle (k : ι) (hk : k ∈ J) : F.x i j ≤ S k := by
    have hjs : j ∉ J.erase k := fun e => hj' (mem_of_mem_erase e)
    have hs : insert j (J.erase k) ⊆ U := insert_subset hju ((erase_subset _ _).trans hsub)
    have hh : (insert j (J.erase k)).card = q-1 := by
      rw [card_insert_of_notMem hjs,card_erase_of_mem hk]; omega
    have h := hm _ (mem_powersetCard.mpr ⟨hs,hh⟩)
    rw [sum_insert hjs,← sum_erase_add J S hk] at h
    exact le_trans (le_max_right 0 _) (show S j ≤ S k by linarith only [h])
  have ht := (sum_le_sum hle).trans hsum
  rw [sum_const,nsmul_eq_mul,hcard,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at ht
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith only [hq']),mul_comm]; exact ht

/-- The row hypothesis is enough, even before using the final maximizer.
Negative correlations need not be separately bounded here. -/
theorem positive_rows_area (hq : 4 ≤ q) (hqn : q ≤ n) (hr : F.PositiveRows q) :
    ∀ i, (q:ℝ)*F.w i ≤ 0.001 := by
  obtain ⟨k,_,hmax⟩ := exists_max_image univ F.w univ_nonempty
  let m := F.w k
  have hm := (F.pos k).le
  obtain ⟨J,hsub,hsum,hrest⟩ := F.largest_row_part hq hqn hr k
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ)-1 := by linarith only [hq']
  let a : ℝ := (1/2000)/((q:ℝ)-1)
  have ha : 0 ≤ a := div_nonneg (by norm_num) hq₀.le
  have hJ : (∑ j ∈ J, F.w j*F.x k j) ≤ m*(1/2000) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hm)
    rw [mul_sum]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (le_max_right _ _) (F.pos j).le).trans
      (mul_le_mul_of_nonneg_right (hmax j (mem_univ _)) (le_max_left _ _))
  have hR : (∑ j ∈ (univ.erase k) \ J, F.w j*F.x k j) ≤ a := by
    have hw : (∑ j ∈ (univ.erase k) \ J, F.w j) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (F.pos i).le)).trans_eq F.mass
    refine le_trans ?_ (mul_le_of_le_one_left ha hw)
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrest j hj) (F.pos j).le
  have h : m ≤ m*(1/2000)+a := by
    refine (F.dependence k).symm.trans_le ?_
    rw [← sum_sdiff hsub]
    exact (add_le_add hR hJ).trans_eq (add_comm _ _)
  have ht : (q:ℝ)*a ≤ 0.0008 := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ hq₀]
    linarith only [hq']
  intro i
  refine (mul_le_mul_of_nonneg_left (show F.w i ≤ m from hmax i (mem_univ _)) (Nat.cast_nonneg q)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q),ht]

lemma row_to_rayleigh {I : Finset ι} {d : ℝ} (hr : ∀ i ∈ I, (∑ j ∈ I, |F.signedEntry i j|) ≤ d)
    (v : ι → ℝ) : |∑ i ∈ I, ∑ j ∈ I, v i*F.signedEntry i j*v j| ≤ d*(∑ i ∈ I, v i^2) := by
  have h (i j : ι) : |v i*F.signedEntry i j*v j| ≤
      (|F.signedEntry i j| * v i^2+|F.signedEntry j i| * v j^2)/2 := by
    rw [F.signed_symm j i,abs_mul,abs_mul]
    have h₁ := sq_nonneg (|v i|-|v j|)
    rw [sub_sq,sq_abs,sq_abs] at h₁
    linarith only [mul_nonneg (abs_nonneg (F.signedEntry i j)) h₁]
  have hh := (abs_sum_le_sum_abs _ I).trans (sum_le_sum (s := I) fun i _ =>
    (abs_sum_le_sum_abs _ I).trans (sum_le_sum (s := I) fun j _ => h i j))
  apply hh.trans
  have he : (∑ i ∈ I, ∑ j ∈ I, |F.signedEntry i j| * v i^2) ≤ d*(∑ i ∈ I, v i^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => |F.signedEntry j i| * v j^2)]
  linarith only [he]

end PachSelection.FacetWeights
