module

public import PachSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}

/-- Opposite edge's *negative* conditional correlation, matching the
paper's `x` sign convention. -/
def opposite (A : ArrayOn ι) (i j k l : ι) :=
  -(conditional A i j k l / √(conditional A i j k k * conditional A i j l l))

lemma opposite_pair (hc : I.card = 4) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    ∃ k l, k ≠ l ∧ rest I i j = {k,l} := by
  apply card_eq_two.mp
  rw [rest, card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩), card_erase_of_mem hi, hc]

/-- The actual four-coordinate derivative factor, including the conditional
bivariate probability. All conditional nondegeneracy is proved, not assumed. -/
theorem four_factor (hP : Plackett ι) (hp : Positive I A) (hi : i ∈ I) (hj : j ∈ I)
    (hne : i ≠ j) (he : rest I i j = {k,l}) (hkl : k ≠ l) :
    factor I A i j = (1 - 2 / π * arcsin (opposite A i j k l)) / √(pairDet A i j) := by
  have h := conditional_positive hp hi hj hne
  rw [he] at h
  have hk : k ∈ ({k,l} : Finset ι) := by simp
  have hl : l ∈ ({k,l} : Finset ι) := by simp
  have hdet := positive_pair_det h hk hl hkl
  rw [factor, ite_eq_right hne, he, bivariate hP hkl h (positive_diag_entry h hk)
    (positive_diag_entry h hl) (sub_pos.mp hdet), opposite, arcsin_neg, mul_neg, sub_neg_eq_add]

end PachSelection.Orthant
