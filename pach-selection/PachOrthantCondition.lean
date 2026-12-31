module

public import PachOrthantBudget

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real

variable {ι : Type} [DecidableEq ι]

/-- Conditioning coordinates `i,j` to zero removes them from the orthant. -/
def rest (I : Finset ι) (i j : ι) := (I.erase i).erase j

def correction (A : ArrayOn ι) (i j k l : ι) :=
  ((A j j * A k i - A i j * A k j) * A l i +
    (A i i * A k j - A i j * A k i) * A l j) / pairDet A i j

/-- Schur complement with respect to the conditioning pair. -/
def conditional (A : ArrayOn ι) (i j : ι) : ArrayOn ι := fun k l => A k l - correction A i j k l

def cross (A : ArrayOn ι) (i j k : ι) := |A k i| + |A k j|

variable {I : Finset ι} {A : ArrayOn ι} {d : ℝ} {i j : ι}

lemma rest_subset (I : Finset ι) (i j : ι) : rest I i j ⊆ I :=
  (erase_subset _ _).trans (erase_subset _ _)

lemma rest_card_lt (hi : i ∈ I) (j : ι) : (rest I i j).card < I.card :=
  (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem hi)

omit [DecidableEq ι] in
lemma cross_nonneg (A : ArrayOn ι) (i j k : ι) : 0 ≤ cross A i j k :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma conditional_symm (hs : ∀ k ∈ I, ∀ l ∈ I, A k l = A l k) (i j : ι) :
    ∀ k ∈ rest I i j, ∀ l ∈ rest I i j, conditional A i j k l = conditional A i j l k := by
  intro k hk l hl
  unfold conditional correction
  rw [hs k (rest_subset _ _ _ hk) l (rest_subset _ _ _ hl)]
  ring

lemma correction_bound (hd : d ≤ 1/100) (ha : cost I A ≤ d)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (k l : ι) :
    |correction A i j k l| ≤ 4 * cross A i j k * cross A i j l := by
  have hdet := (pair_bounds hd ha hi hj hne).1
  have hd' (r : ι) (hr : r ∈ I) : |A r r| ≤ 2 := by
    have h := diagonal_bounds ha hr
    rw [abs_le]
    constructor <;> linarith
  have ho : |A i j| ≤ 2 := (offdiag_le ha hi hj hne).trans (by linarith)
  have hh (a b x y : ℝ) (hu : |a| ≤ 2) (hv : |b| ≤ 2) :
      |a*x-b*y| ≤ 2 * (|x|+|y|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  have hx := hh _ _ (A k i) (A k j) (hd' _ hj) ho
  have hy := hh _ _ (A k j) (A k i) (hd' _ hi) ho
  rw [add_comm |A k j|] at hy
  have hpos : 0 ≤ cross A i j k * cross A i j l :=
    mul_nonneg (cross_nonneg _ _ _ _) (cross_nonneg _ _ _ _)
  unfold correction
  rw [abs_div, abs_of_pos (by linarith : 0 < pairDet A i j), div_le_iff₀ (by linarith)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ 2*cross A i j k * cross A i j l := by
      unfold cross
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ ≤ _ := by nlinarith only [hpos, mul_le_mul_of_nonneg_left hdet hpos]

lemma removed_cost (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    cost (rest I i j) A + ∑ k ∈ rest I i j, cross A i j k ≤ cost I A := by
  have hj' : j ∈ I.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  unfold cost
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (rest_subset I i j)
    (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  apply sum_le_sum
  intro k hk
  obtain ⟨hkj, hki⟩ := mem_erase.mp hk
  have he₁ := sum_erase_add I (fun l => |residual A k l|) hi
  have he₂ := sum_erase_add (I.erase i) (fun l => |residual A k l|) hj'
  rw [← he₁, ← he₂, add_assoc]
  simp only [rest, cross, residual, ite_eq_right hkj, ite_eq_right (ne_of_mem_erase hki),
    sub_zero, add_comm |A k j|, le_refl]

/-- Conditioning does not consume any extra entrywise error budget: the
quadratic correction costs less than the removed cross rows. -/
lemma conditional_cost (hd : d ≤ 1/100) (ha : cost I A ≤ d)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : cost (rest I i j) (conditional A i j) ≤ d := by
  let R := rest I i j
  let u := ∑ k ∈ R, cross A i j k
  have hu : 0 ≤ u := sum_nonneg fun k _ => cross_nonneg _ _ _ _
  have hr : cost R A + u ≤ d := (removed_cost hi hj hne).trans ha
  have hu' : u ≤ 1/100 := by linarith only [hr, hd, cost_nonneg R A]
  calc
    _ ≤ cost R A + 4*u*u := by
      have he : 4*u*u = ∑ k ∈ R, ∑ l ∈ R, 4 * cross A i j k * cross A i j l := by
        simp only [← mul_sum, ← sum_mul, u]
      rw [he]
      unfold cost R
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro l _
      have he : residual (conditional A i j) k l = residual A k l - correction A i j k l := by
        unfold residual conditional
        ring
      rw [he]
      exact (abs_sub _ _).trans (add_le_add_right (correction_bound hd ha hi hj hne k l) _)
    _ ≤ _ := by nlinarith only [hr, hu, mul_le_mul_of_nonneg_right hu' hu]

end PachSelection.Orthant
