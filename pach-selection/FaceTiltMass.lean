module

public import FaceTiltBoundary
public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real Flux
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma unit_diag_positive (hd : ∀ i ∈ I, A i i = 1) : Positive I (diag A) := by
  refine positive_of_cost (diag_symm A I) ?_
  have hz (i : ι) (hi : i ∈ I) (j : ι) : residual (diag A) i j = 0 := by
    simp [residual,diag,hd i hi]
  have hh : cost I (diag A) = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j _ => by rw [hz i hi,abs_zero]
  rw [hh]; norm_num

def totalEdges (I : Finset ι) (A : ArrayOn ι) := ∑ i ∈ I, ∑ j ∈ I, (diag A i j-A i j)

lemma lower_rate (ha : Positive I A) (hd : ∀ i ∈ I, A i i = 1)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    totalEdges I A*ratio I (segment A (diag A) t) ≤ edgeSum I A (diag A) (segment A (diag A) t) := by
  have hp := positive_segment_closed ha (unit_diag_positive hd) ht
  have h₁ (i) (hi : i ∈ I) : segment A (diag A) t i i = 1 := by simp [segment,diag,hd i hi]
  have h₂ (i) (hi : i ∈ I) (j) (hj : j ∈ I) (h : i ≠ j) : segment A (diag A) t i j ≤ 0 := by
    simp only [segment,diag,ite_eq_right h,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hn i hi j hj h)
  rw [totalEdges,sum_mul,edgeSum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  by_cases h : i = j
  · subst j; simp [diag]
  exact mul_le_mul_of_nonneg_left (factor_lower hp h₂ h₁ i hi j hj h)
    (by rw [diag,ite_eq_right h]; exact sub_nonneg.mpr (hn i hi j hj h))

theorem ratio_mass_upper (ha : Positive I A) (hd : ∀ i ∈ I, A i i = 1)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) :
    ratio I A ≤ exp (-(totalEdges I A)/π) := by
  have h := plackett ι I A (diag A) ha (unit_diag_positive hd) (by simp [diag])
  let f := fun t => ratio I (segment A (diag A) t)*exp (t*(-totalEdges I A/π))
  have hh : f 0 ≤ f 1 := by
    apply endpoint_comparison zero_le_one
    intro t ht
    refine ⟨_,?_,(h t ht).mul (((hasDerivAt_id' t).mul_const (-totalEdges I A/π)).exp)⟩
    have he := mul_le_mul_of_nonneg_right (lower_rate ha hd hn ht) (exp_pos (t*(-totalEdges I A/π))).le
    rw [show t*(-totalEdges I A/π) = -(t*totalEdges I A/π) by ring] at he
    field_simp
    linarith only [he]
  have h₀ : segment A (diag A) 0 = A := by funext i j; simp [segment]
  have h₁ : segment A (diag A) 1 = diag A := by funext i j; simp [segment]
  simpa only [f,h₀,h₁,zero_mul,exp_zero,mul_one,one_mul,ratio_diag I A
    (fun i hi => (hd i hi).symm ▸ zero_lt_one)] using hh

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Finset Real Orthant GramLift.Layer
variable {n : ℕ} (F : FacetWeights n)

lemma row_mass_test {I : Finset (Fin (n+2))} (ha : Positive I F.covariance)
    (hn : ∀ i j, i ≠ j → 0 ≤ F.x i j) {η : ℝ} (hr : exp (-η*I.card) ≤ ratio I F.covariance) :
    (∑ i ∈ I, GramLift.Layer.row F.signedEntry I i) ≤ π*η*I.card := by
  have hu := ratio_mass_upper ha (by simp [covariance]) (fun i _ j _ hij => by simp [covariance,hij,hn i j hij])
  have he : totalEdges I F.covariance = ∑ i ∈ I, GramLift.Layer.row F.signedEntry I i := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [signedEntry,Orthant.diag,covariance,h]
  have hh := (le_div_iff₀ pi_pos).mp (exp_le_exp.mp (hr.trans hu))
  rw [he] at hh
  linarith only [hh]

end PachSelection.FacetWeights
