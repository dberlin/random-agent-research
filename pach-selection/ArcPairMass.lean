module

public import ArcDihedral
public import PachTripleStability

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n : ℕ} (F : FacetWeights n)

lemma weighted_row_ceiling (i : Fin (n+2)) :
    ∑ j, F.w j * max 0 (F.H i j) ≤ F.M - s n := by
  calc
    _ ≤ ∑ j, F.w j * (F.M - s n) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (max_le (sub_nonneg.mpr F.s_le) ?_) (F.pos j).le
      by_cases h : i = j
      · rw [H,ite_eq_left h]; exact sub_nonneg.mpr F.s_le
      rw [H,ite_eq_right h]
      exact sub_le_sub (edge_le F.x h) le_rfl
    _ = _ := by rw [← sum_mul,F.mass,one_mul]

lemma mass_ceiling : F.defectMass ≤ 2*((n:ℝ)+2)*(F.M - s n) := by
  rw [F.defectMass_eq]
  have h := sum_le_sum (s:=univ) fun i _ => F.weighted_row_ceiling i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at h
  linarith only [h]

lemma excess_ceiling : F.U ≤ F.M - s n := by
  apply sup'_le
  intro i _
  rw [← F.row_full]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right _ (F.H i j))
    (F.pos j).le).trans (F.weighted_row_ceiling i)

theorem distance_ceiling (hh : ∀ i j, |F.H i j| ≤ 2) :
    F.distance ≤ 16*((n:ℝ)+2)^2*(F.M - s n) := by
  have ha := mul_le_mul_of_nonneg_left F.mass_ceiling (by positivity : 0 ≤ (n:ℝ)+2)
  have hb := mul_le_mul_of_nonneg_left F.excess_ceiling (sq_nonneg ((n:ℝ)+2))
  linarith only [F.distance_from_mass hh,ha,hb]

end PachSelection.FacetWeights
