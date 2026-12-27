module

public import Thm7_Trim

/-! # Two rounds of multiplicative trimming on address cubes -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset BoundedDiff
open scoped BigOperators Classical

noncomputable section

variable {b B : ℕ}

def firstCut (Φ : Finset (Fin B × Fin b)) (X : Addr b B) (R : ℝ) :=
  discard (rowLaw Φ X) (fun _ => ∅) (R * (B / (2 : ℝ)^b))

def bothCuts (Φ F : Finset (Fin B × Fin b)) (X : Addr b B) (R : ℝ) :=
  discard (rowLaw F X) (firstCut Φ X R) (R * (2 * (R * (B / (2 : ℝ)^b))))

def penalty (Φ F : Finset (Fin B × Fin b)) (X : Addr b B) (R : ℝ) :=
  ∏ i ∈ freeRows F, charge (rowLaw F X) (bothCuts Φ F X R) R i

theorem penalty_pos (Φ F : Finset (Fin B × Fin b)) (X : Addr b B) {R : ℝ} (hR : 0 ≤ R) :
    0 < penalty Φ F X R := prod_pos fun i _ => zero_lt_one.trans_le
      (charge_one_le _ _ (rowLaw_nonneg F X) hR i)

theorem expect_merge (Φ : Finset (Fin B × Fin b)) (f : Addr b B → ℝ) :
    (𝔼 X, 𝔼 Z, f (merge Φ X Z)) = 𝔼 X, f X := by
  have hN : (Fintype.card (Addr b B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← sum_div, sum_merge, mul_div_cancel_left₀ _ hN]

theorem law_update {Φ F : Finset (Fin B × Fin b)} (hsub : F ⊆ Φ) (X Z : Addr b B)
    (i : Fin B) (a : Word b) :
    (𝔼 w, rowLaw F (merge Φ X (Function.update Z i w)) i a) = rowLaw Φ X i a := by
  refine (expect_congr rfl ?_).trans (expect_rowLaw_merge hsub X i a)
  intro w _
  apply rowLaw_congr_row F i _ a
  apply merge_row Φ X
  exact Function.update_self i w Z

theorem first_average (Φ : Finset (Fin B × Fin b)) (hB : 0 < B) {R : ℝ} (hR : 0 ≤ R) :
    (𝔼 X, ∏ i, charge (rowLaw Φ X) (firstCut Φ X R) R i) ≤ Real.exp B := by
  let P := fun (_ : Fin B) (_ : Word b) => (1 : ℝ) / 2^b
  have hmean (X : Addr b B) (i : Fin B) (a : Word b) :
      (𝔼 w, rowLaw Φ (Function.update X i w) i a) = P i a := by
    have h := law_update (subset_univ Φ) X X i a
    have he (Z : Addr b B) : merge univ X Z = Z := by ext; simp [merge]
    simp only [he] at h
    rw [h]; simp [P, rowLaw]
  have hpool (a : Word b) : ∑ i, retained P (fun _ => ∅) i a ≤ (B : ℝ) / 2^b := by
    simp [retained, P, div_eq_mul_inv]
  have h := expect_charge_le P (fun _ => ∅) (by intros; unfold P; positivity) (rowLaw Φ)
    (rowLaw_nonneg Φ) (rowLaw_sum Φ) (fun X Y i hi => funext (rowLaw_congr_row Φ i hi))
    hmean univ (by positivity) hR hpool
  simpa only [firstCut, charge, sum_empty, mul_zero, add_zero, prod_const_one, mul_one] using h

/-- The law at the first stage is fixed when the flags are resampled. -/
theorem penalty_average (Φ : Finset (Fin B × Fin b))
    (F : Addr b B → Finset (Fin B × Fin b)) (hsub : ∀ X, F X ⊆ Φ)
    (hdep : ∀ X Y, SameOff Φ X Y → F Y = F X)
    (hB : 0 < B) {R : ℝ} (hR : 0 < R)
    (hcap : ∀ X, ∀ i ∈ freeRows (F X), ∀ a, rowLaw Φ X i a ≤ R * (B / (2 : ℝ)^b)) :
    (𝔼 X, penalty Φ (F X) X R) ≤ Real.exp B * Real.exp B := by
  rw [← expect_merge Φ (fun X => penalty Φ (F X) X R)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_average Φ hB hR.le) (Real.exp_pos _).le)
  rw [mul_expect]
  refine expect_le_expect fun X _ => ?_
  have hF (Z : Addr b B) : F (merge Φ X Z) = F X := hdep X _ (sameOff_merge _ _ _)
  have hD (Z : Addr b B) : firstCut Φ (merge Φ X Z) R = firstCut Φ X R := by
    have he : rowLaw Φ (merge Φ X Z) = rowLaw Φ X :=
      funext fun i => funext (rowLaw_of_sameOff (sameOff_merge Φ X Z) i)
    rw [firstCut, firstCut, he]
  have hpool (a : Word b) := retained_le (rowLaw Φ X) (fun _ => ∅) (rowLaw_nonneg Φ X)
    (freeRows (F X)) (by positivity) (hcap X) a
  have h := expect_charge_le (rowLaw Φ X) (firstCut Φ X R) (rowLaw_nonneg Φ X)
    (fun Z => rowLaw (F X) (merge Φ X Z)) (fun Z => rowLaw_nonneg (F X) (merge Φ X Z))
    (fun Z => rowLaw_sum (F X) (merge Φ X Z))
    (fun Z Z' i hi => funext (rowLaw_congr_row (F X) i (merge_row Φ X (Z := Z) (Z' := Z') hi)))
    (law_update (hsub X) X) (freeRows (F X)) (by positivity) hR.le hpool
  simp only [penalty, bothCuts, hF, hD]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← prod_sdiff (subset_univ (freeRows (F X)))]
  refine le_mul_of_one_le_left
    (prod_nonneg fun i _ => zero_le_one.trans (charge_one_le _ _ (rowLaw_nonneg Φ X) hR.le i)) ?_
  refine le_trans (show (1 : ℝ) ≤ ∏ _i ∈ univ \ freeRows (F X), (1 : ℝ) by simp) ?_
  exact prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
    charge_one_le _ _ (rowLaw_nonneg Φ X) hR.le i

theorem penalty_pool (Φ F : Finset (Fin B × Fin b)) (X : Addr b B) {R : ℝ} (hR : 0 < R)
    (hcap : ∀ i ∈ freeRows F, ∀ a, rowLaw F X i a ≤ R * (2 * (R * (B / (2 : ℝ)^b))))
    (a : Word b) :
    ∑ i ∈ freeRows F, retained (rowLaw F X) (bothCuts Φ F X R) i a ≤
      4 * R^2 * B / (2 : ℝ)^b := by
  refine (retained_le _ (firstCut Φ X R) (rowLaw_nonneg F X) _ (by positivity) hcap a).trans ?_
  apply le_of_eq; ring

end

end SelectiveLookup.Thm7
