module

public import FaceLayerSpectral

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Layer
open Real Finset
variable {ι : Type} {X : ι → ι → ℝ} {q : ℕ}

def excess (d : ι → ℝ) (i : ι) := max (d i-1) 0

def RowTests (X : ι → ι → ℝ) (q : ℕ) (p : ℝ) :=
  ∀ I : Finset ι, I.card ≤ q → (∑ i ∈ I, row X I i) ≤ p*I.card ∧
    energy I (excess (row X I)) ≤ p*I.card

lemma RowTests.row_energy {p : ℝ} (ht : RowTests X q p) (hx : ∀ i j, 0 ≤ X i j)
    (I : Finset ι) (hi : I.card ≤ q) : energy I (row X I) ≤ 4*p*I.card := by
  have hh (i : ι) : row X I i^2 ≤ 2*row X I i+2*excess (row X I) i^2 := by
    have hu : 0 ≤ row X I i := sum_nonneg fun j _ => hx i j
    unfold excess
    rcases le_total 1 (row X I i) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith only [sq_nonneg (row X I i-1)]
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left h hu,hu]
  have hs := sum_le_sum (s := I) fun i _ => hh i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  obtain ⟨h₁,h₂⟩ := ht I hi
  unfold energy at h₂ ⊢
  linarith only [hs,h₁,h₂]

lemma budget_le {m : ℕ} (hq : 1 ≤ q) (hm : m ≤ q) : budget m ≤ 1+log (q:ℝ) := by
  unfold budget
  split
  · exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast hq))
  next h => exact add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (by exact_mod_cast hm))

lemma price {h : ℝ} (hq : 1 ≤ q) (hh : 0 < h)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ h) :
    π*((q:ℝ)/h)*(1+log (q:ℝ)) ≤ 0.0000000004 := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := mul_le_mul_of_nonneg_right (pi_lt_four.le)
    (show 0 ≤ (q:ℝ)*(1+log (q:ℝ)) from mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg zero_le_one (log_nonneg h₁)))
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hh]
  linarith only [hs,hp]

lemma budget_price {p : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hs : p*(1+log (q:ℝ)) ≤ 0.0000000004)
    {m : ℕ} (hm : m ≤ q) : 2*√(4*p)*√(budget m) ≤ 0.0001 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (budget_nonneg _)]
  linarith only [hs,mul_le_mul_of_nonneg_left (budget_le hq hm) hp]

end PachSelection.GramLift.Layer

namespace PachSelection.FacetWeights
open GramLift.Layer Real Finset
variable {n q : ℕ} (F : FacetWeights n)

theorem gram_of_row_tests {p : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q)
    (hs : p*(1+log (q:ℝ)) ≤ 0.0000000004)
    (hx : ∀ i j, 0 ≤ F.signedEntry i j) (ht : RowTests F.signedEntry q p) : F.GramRestricted q := by
  constructor
  · intro I hi v
    have he := spectral F.signed_symm hx (show 0 ≤ 4*p by positivity) I
      (fun J hJ => ht.row_energy hx J ((card_le_card hJ).trans hi)) v
    exact he.trans (mul_le_mul_of_nonneg_right (budget_price hp hq hs hi) (energy_nonneg I v))
  right
  intro I hi _
  have h₁ := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
  have hu : p ≤ 0.00000001 := by linarith only [hs,mul_nonneg hp h₁]
  exact (ht I hi).1.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

/-- Here the mathematical number of facets is `n+2`, so the Schur-invariant
remainder is `n+2-q`, not `n-q` in the Lean indexing. -/
theorem logarithmic_gram (hq : 4 ≤ q) (hqn : q ≤ n)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q)
    (hx : ∀ i j, 0 ≤ F.signedEntry i j)
    (ht : RowTests F.signedEntry q (π*((q:ℝ)/((n:ℝ)+2-q)))) : F.GramRestricted q := by
  have hh : 0 < (n:ℝ)+2-q := by linarith only [show (q:ℝ) ≤ n by exact_mod_cast hqn]
  exact F.gram_of_row_tests (by positivity) (by omega) (price (by omega) hh hs) hx ht

end PachSelection.FacetWeights
