module

public import PachTripleEdge

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma deficit_sum : ∑ i, F.d i ≤ ((n:ℝ)+2)*F.U := by
  have h := F.positive_parts univ
  rw [Y,F.centered,zero_add,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at h
  exact h

lemma deficit_weighted : ∑ j, F.w j*F.d j ≤ F.U := by
  have he (j : ι) : F.w j*F.d j ≤ (1/((n:ℝ)+2))*F.d j := by
    by_cases h : 0 ≤ F.y j
    · simp [d,max_eq_left (neg_nonpos.mpr h)]
    apply mul_le_mul_of_nonneg_right _ (F.d_nonneg j)
    exact le_of_not_ge fun hj => h (mul_nonneg (by unfold s; positivity) (sub_nonneg.mpr hj))
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [← mul_sum,one_div,inv_mul_le_iff₀ (by positivity)]
  exact F.deficit_sum

lemma deficit_square : ∑ i, (F.d i)^2 ≤ 2*F.U := by
  have he (i : ι) : F.d i ≤ 2/((n:ℝ)+2) := by
    apply max_le (by positivity)
    unfold y
    have hs : s n ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp
    have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1/((n:ℝ)+2) by positivity)
    have h₂ := mul_nonneg (show 0 ≤ 1+s n by unfold s; positivity) (F.pos i).le
    rw [show 2 / ((n:ℝ)+2) = 2 * (1 / ((n:ℝ)+2)) by ring]
    linarith only [h₁,h₂]
  calc
    _ ≤ ∑ i, (2/((n:ℝ)+2))*F.d i := by
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (he i) (F.d_nonneg i)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left F.deficit_sum (by positivity : 0 ≤ 2/((n:ℝ)+2))).trans_eq
        (by field_simp)

def defectMass := ∑ i, ∑ j, F.w j * |F.H i j|

lemma defectMass_eq : F.defectMass = 2*∑ i, ∑ j, F.w j*max 0 (F.H i j) := by
  have h (i j : ι) : F.w j * |F.H i j| = 2*(F.w j*max 0 (F.H i j)) - F.w j*F.H i j := by
    rcases le_total 0 (F.H i j) with h|h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_nonpos h,max_eq_left h]; ring
  simp only [defectMass,h,sum_sub_distrib,← mul_sum,F.row_full,F.centered,sub_zero]

theorem defectMass_bound {e : ℝ} (hN : 3 ≤ n) (he : 0 ≤ e) (hu : tripleSlack n*F.U ≤ 4*e)
    (h : ∀ i j, tripleSlack n*max 0 (F.H i j) ≤ 2*(e+(F.d i+F.d j))) :
    tripleSlack n ^ 2 * F.defectMass ≤ 36*((n:ℝ)+2)*e := by
  let N := (n:ℝ)+2
  have hn : 0 ≤ N := by unfold N; positivity
  have hl := tripleSlack_pos hN
  have hs : tripleSlack n ≤ 1 := by unfold tripleSlack; exact sub_le_self _ (by positivity)
  have hrow (i : ι) : tripleSlack n*(∑ j, F.w j*max 0 (F.H i j)) ≤ 2*(e+F.d i+F.U) := by
    have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h i j) (F.pos j).le
    have hr (j : ι) : F.w j * (tripleSlack n*max 0 (F.H i j)) =
        tripleSlack n*(F.w j*max 0 (F.H i j)) := by ring
    have ht (j : ι) : F.w j * (2*(e+(F.d i+F.d j))) =
        2*((e+F.d i)*F.w j + F.w j*F.d j) := by ring
    simp only [hr,ht,← mul_sum,sum_add_distrib,F.mass,mul_one] at h₁
    linarith only [h₁,F.deficit_weighted]
  have hsum := sum_le_sum (s := univ) fun i _ => hrow i
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.cast_add,
    Nat.cast_ofNat,nsmul_eq_mul] at hsum
  have h₂ : tripleSlack n*F.defectMass ≤ 4*N*(e+2*F.U) := by
    rw [F.defectMass_eq]
    unfold N
    linarith only [hsum,F.deficit_sum]
  change _ ≤ 36*N*e
  linarith only [mul_le_mul_of_nonneg_left h₂ hl.le,mul_le_mul_of_nonneg_left hu hn,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hn he)]

end PachSelection.FacetWeights
