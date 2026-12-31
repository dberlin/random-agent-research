module

public import PachFacetChoice

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset

variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def center (n : ℕ) := 1 / ((n : ℝ) + 2)

lemma Y_W (I : Finset ι) : F.Y I = (1 + s n) * (F.W I - I.card * center n) := by
  unfold Y y W center
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]

lemma V_range (I : Finset ι) :
    center n * F.Y I ≤ F.V I ∧ F.V I ≤ center n * F.Y I + F.V univ := by
  have hp : 0 < 1 + s n := by unfold s; positivity
  have he : (1+s n)*(F.V I - center n * F.Y I) = ∑ i ∈ I, F.y i ^ 2 := by
    unfold V Y
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold y center
    ring
  constructor
  · rw [← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ hp
    rw [he]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [add_comm, ← sub_le_iff_le_add]
    apply le_of_mul_le_mul_left _ hp
    rw [he, F.variance]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Keep both signs in the internal-edge charge. The term involving `V`
vanishes identically at the first extension. -/
lemma internal_refined (I : Finset ι) (a : ℝ) :
    F.internal I ≤ ((I.card : ℝ)-1)*F.W I*F.P a -
      a * (((I.card : ℝ)-2)*F.V I + F.W I*F.Y I) := by
  have hrow (j : ι) (hj : j ∈ I) :
      (∑ i ∈ I, F.H i j) ≤ ((I.card : ℝ)-1)*F.P a - a*(F.Y I + ((I.card : ℝ)-2)*F.y j) := by
    have hc : ((I.erase j).card : ℝ) = I.card - (1 : ℝ) := by
      rw [card_erase_of_mem hj, Nat.cast_sub (card_pos.mpr ⟨j,hj⟩), Nat.cast_one]
    have he := sum_erase_add I F.y hj
    have hp : (∑ i ∈ I.erase j, (F.H i j + a*(F.y i + F.y j))) ≤ ∑ _i ∈ I.erase j, F.P a :=
      sum_le_sum fun i hi => edge_le (fun k l => F.H k l + a*(F.y k + F.y l)) (ne_of_mem_erase hi)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, hc, eq_sub_of_add_eq he] at hp
    rw [← sum_erase_add _ _ hj, show F.H j j = 0 by simp [H]]
    unfold Y
    linarith only [hp]
  unfold internal
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ I, F.w j * (((I.card : ℝ)-1)*F.P a - a*(F.Y I + ((I.card : ℝ)-2)*F.y j)) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow j hj) (F.pos j).le
    _ = _ := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      have he : (∑ j ∈ I, F.w j * (a * (((I.card : ℝ)-2)*F.y j))) =
          a * ((I.card : ℝ)-2) * F.V I := by
        rw [V, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [he, ← sum_mul, ← sum_mul]
      unfold W
      ring

/-- Algebraic loss bound common to both four-facet extensions. The positive
case completes the square in `W-rℓ`, avoiding division by `1+s`. -/
lemma refined_loss {r w u y p e b L z s₀ : ℝ}
    (hr : 2 ≤ r) (hL : 0 ≤ L) (hL' : L ≤ 1/140) (hw : w ≤ 0.153)
    (hu : 3.66*u ≤ p) (hy : y ≤ r*u) (hp : 0 ≤ p) (hp' : p ≤ 0.335)
    (he : 0 ≤ e) (hs : 0 ≤ s₀) (hy' : y = (1+s₀)*(w-r*L))
    (hc : 0 ≤ 3.78*r+b) (hc' : (3.78+e)*r+b ≤ 140*e)
    (hz : e*r*100/366 + ((r-1)*r/140 + (r-1)^2 * 335/15120)*1000/847 ≤ z) :
    -z*p ≤ -e*y + (((3.78*w+b*L)*y - (r-1)*w*p) / (1-w)) := by
  let K := (r-1)*r/140 + (r-1)^2 * 335/15120
  have hr₀ : 0 ≤ r-1 := by linarith
  have hr' : 0 ≤ r := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have h₁ : (r-1)*(r*L)*p ≤ (r-1)*r/140*p := by
    linarith only [mul_le_mul_of_nonneg_left hL' (mul_nonneg (mul_nonneg hr₀ hr') hp)]
  have h₂ : K*p / (1-w) ≤ K*p*1000/847 := by
    rw [show K*p*1000/847 = K*p/(847/1000) by rw [div_div_eq_mul_div]]
    exact div_le_div_of_nonneg_left (mul_nonneg hK hp) (by norm_num) (by linarith)
  have h₃ : e*r*100/366*p + K*p*1000/847 ≤ z*p := by
    change e*r*100/366 + K*1000/847 ≤ z at hz
    linarith only [mul_le_mul_of_nonneg_right hz hp]
  have hden : 0 < 1-w := by linarith
  by_cases h : y ≤ 0
  · have hW : w ≤ r*L := by
      by_contra! hlt
      exact (not_lt_of_ge h) (hy'.symm ▸ mul_pos (show 0 < 1+s₀ by linarith) (sub_pos.mpr hlt))
    have hcoeff : 3.78*w+b*L-e*(1-w) ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_right hc' hL, mul_le_mul_of_nonneg_left hL' he,
        mul_le_mul_of_nonneg_left hW (show 0 ≤ 3.78+e by linarith)]
    have hW' := mul_le_mul_of_nonneg_left hW (mul_nonneg hr₀ hp)
    have hK' : (r-1)*r/140*p ≤ K*p := by
      unfold K
      linarith only [mul_nonneg (sq_nonneg (r-1)) hp]
    have haux : -(K*p)/(1-w) ≤ -e*y + ((3.78*w+b*L)*y-(r-1)*w*p)/(1-w) := by
      rw [← mul_div_cancel_right₀ (-e*y) hden.ne', ← add_div, div_le_div_iff_of_pos_right hden]
      linarith only [mul_nonneg_of_nonpos_of_nonpos hcoeff h, hW', h₁, hK']
    rw [neg_div] at haux
    linarith only [haux, h₂, h₃, mul_nonneg (mul_nonneg he hr') hp]
  · have hw₀ : 0 ≤ w-r*L := by
      exact nonneg_of_mul_nonneg_right (hy' ▸ (not_le.mp h).le) (by linarith : 0 < 1+s₀)
    have hsq := sq_nonneg (2*3.78*(w-r*L) - (r-1)*p)
    have hnum : -(K*p) ≤ (3.78*w+b*L)*y - (r-1)*w*p := by
      unfold K
      linarith only [h₁, hsq, mul_nonneg (mul_nonneg hc hL) (not_le.mp h).le,
        mul_le_mul_of_nonneg_right (show w-r*L ≤ y by nlinarith) hw₀,
        mul_le_mul_of_nonneg_left hp' (mul_nonneg (sq_nonneg (r-1)) hp)]
    have haux := div_le_div_of_nonneg_right hnum hden.le
    rw [neg_div] at haux
    linarith only [haux, h₂, h₃, mul_le_mul_of_nonneg_left hy he,
      mul_le_mul_of_nonneg_left hu (mul_nonneg he hr')]

end PachSelection.FacetWeights
