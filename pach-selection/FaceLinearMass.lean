module

public import FaceSchurLower
public import FaceTiltMass
public import FaceClippedGain

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Clipped Real Finset GramLift.Layer
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def LightMass (q : ℕ) := ∀ I : Finset ι, I.card ≤ q →
  (∑ i ∈ I, GramLift.Layer.row F.signedEntry I i) ≤ 0.0000000001*I.card

lemma small_positive_of_mass (h : F.LightMass q) : SmallPositive F q := by
  intro I hi _
  exact (h I hi).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

lemma entry_of_mass (hq : 2 ≤ q) (h : F.LightMass q) (i j : ι) :
    F.signedEntry i j ≤ 0.0000000001 := by
  by_cases e : i = j
  · simp [signedEntry,e]; norm_num
  have hh := h {i,j} (by rw [card_pair e]; exact hq)
  have hd (k : ι) : F.signedEntry k k = 0 := by simp [signedEntry]
  simp only [GramLift.Layer.row,card_pair e,sum_pair e,hd,F.signed_symm j i] at hh
  norm_num at hh
  linarith only [hh]

lemma linear_numbers (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001) :
    π*((q:ℝ)/((n:ℝ)+2-q)) ≤ 0.0000000001 ∧ 1/(1+s n-(q:ℝ)*s n) ≤ 1+0.0000002 := by
  have h : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hp : 0 < (n:ℝ)+2-q := by linarith only [h]
  rw [fraction,div_le_iff₀ (by positivity)] at hδ
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg q),hδ,hp]
  rw [show 1+s n-(q:ℝ)*s n = ((n:ℝ)+2-q)/((n:ℝ)+1) by unfold s; field_simp; ring,
    one_div,inv_div,div_le_iff₀ hp]
  linarith only [hδ,hp]

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open FacetWeights FacetWeights.Clipped Real Finset
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

theorem linear_mass (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) (hmin : benchmark hqn ≤ T.minimumAngle hqn)
    (ih : ∀ I : Finset ι, I.Nonempty → I.card ≤ q → ∀ U : FacetSimplex (n-I.card),
      (∀ i j, i ≠ j → U.dihedral i j ≤ π/2) →
        U.minimumAngle (Nat.sub_le_sub_right hqn I.card) ≤ benchmark (Nat.sub_le_sub_right hqn I.card)) :
    T.weights.LightMass q := by
  intro I hi
  rcases eq_empty_or_nonempty I with e|h
  · simp [e]
  have hm := T.completion_ratio hqn hd hmin I hi (ih I h hi)
  have hn (i j) (hij : i ≠ j) : 0 ≤ T.weights.x i j :=
    neg_nonneg.mpr ((T.dihedral_nonobtuse i j).mp (hd i j hij))
  exact (T.weights.row_mass_test (T.gram_positive I (by omega)) hn hm).trans
    (mul_le_mul_of_nonneg_right (linear_numbers hqn hδ).1 (Nat.cast_nonneg _))

end PachSelection.FacetSimplex
