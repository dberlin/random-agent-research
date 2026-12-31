module

public import PachFacetMargin
public import PachOrthantRate

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights

open Finset Real Orthant

variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- Outward facet normals have correlations `-xᵢⱼ` off the diagonal. -/
def covariance : ArrayOn ι := fun i j => if i = j then 1 else -F.x i j

def regular (n : ℕ) : ArrayOn (Fin (n+2)) := fun i j => if i = j then 1 else -s n

def angle (I : Finset ι) := probability I F.covariance

def regularAngle (I : Finset ι) := probability I (regular n)

lemma covariance_symm (i j : ι) : F.covariance i j = F.covariance j i := by
  simp only [covariance, F.symm i j, eq_comm (a := i) (b := j)]

lemma regular_symm (i j : ι) : regular n i j = regular n j i := by
  simp only [regular, eq_comm (a := i) (b := j)]

lemma regular_cost (I : Finset ι) : cost I (regular n) ≤ (I.card : ℝ)^2 * s n := by
  have hs : 0 ≤ s n := by unfold s; positivity
  calc
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ I, s n := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i = j <;> simp [h, Orthant.residual, regular, abs_of_nonneg hs, hs]
    _ = _ := by simp [sq, mul_assoc]

lemma gap_eq (i j : ι) : regular n i j - F.covariance i j = F.H i j := by
  by_cases h : i = j <;> simp [h, regular, covariance, H]
  ring

lemma gap_abs (I : Finset ι) :
    (∑ i ∈ I, ∑ j ∈ I, |regular n i j - F.covariance i j|) = 4 * F.B I - 2 * F.S I := by
  have h (i j : ι) : |regular n i j - F.covariance i j| = 2 * max 0 (F.H i j) - F.H i j := by
    rw [F.gap_eq]
    rcases le_total 0 (F.H i j) with hh | hh
    · rw [abs_of_nonneg hh, max_eq_right hh]; ring
    · rw [abs_of_nonpos hh, max_eq_left hh]; ring
  simp only [h, sum_sub_distrib, ← mul_sum, S, B]
  ring

lemma covariance_cost (I : Finset ι) (hS : 0 ≤ F.S I) :
    cost I F.covariance ≤ 2 * (I.card : ℝ)^2 * F.M := by
  have hs : 0 ≤ s n := by unfold s; positivity
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (2 * F.M - F.H i j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        simp only [Orthant.residual, covariance, H, ite_true, sub_self, abs_zero, sub_zero]
        linarith [F.M_pos]
      · have hx : F.x i j ≤ F.M := edge_le F.x h
        simp only [Orthant.residual, covariance, H, ite_eq_right h, sub_zero, abs_neg, abs_le]
        constructor <;> linarith [F.M_pos]
    _ ≤ _ := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
      unfold S at hS
      linarith only [hS]

lemma ratio_lt_angle {I : Finset ι} (h : ratio I F.covariance < ratio I (regular n)) :
    F.angle I < regularAngle I :=
  lt_of_mul_lt_mul_left h (show 0 ≤ (2 : ℝ)^I.card by positivity)

/-- Theorem 13, small correlations. The comparison is strict away from the
regular array and the quantitative deficit is in units of `2^(-q) / π`. -/
theorem small_comparison (hP : Plackett ι) (q : ℕ) (hq : 4 ≤ q)
    (hM : F.M ≤ 1 / (100 * (q : ℝ)^4)) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ I : Finset ι, I.card = q ∧ F.angle I < regularAngle I ∧
      0 < F.S I ∧ F.S I / 5 ≤ π * (2 : ℝ)^q * (regularAngle I - F.angle I) := by
  obtain ⟨I, hc, hB, hsel⟩ := F.small_selection q hq hM hn
  have hq' : 4 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hS : 0 < F.S I := pos_of_mul_pos_right (hB.trans_le hsel) (by positivity)
  let d := 2 * (q : ℝ)^2 * F.M
  have hd₀ : 0 < d := mul_pos (by positivity) F.M_pos
  have hp : (q : ℝ)^4 * F.M ≤ 1/100 := by
    rw [le_div_iff₀ (by positivity)] at hM
    linarith only [hM]
  have hd : d ≤ 1/100 := by
    unfold d
    refine le_trans (mul_le_mul_of_nonneg_right ?_ F.M_pos.le) hp
    nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) (show 0 ≤ (q : ℝ)^2 - 2 by nlinarith)]
  have ha : cost I F.covariance ≤ d := by
    simpa only [hc] using F.covariance_cost I hS.le
  have hr : cost I (regular n) ≤ d := by
    refine (regular_cost I).trans ?_
    rw [hc]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left F.s_le (sq_nonneg (q : ℝ)),
      mul_nonneg (sq_nonneg (q : ℝ)) F.M_pos.le]
  have hh := linear_error hP hd (fun i _ j _ => F.covariance_symm i j)
    (fun i _ j _ => regular_symm i j) ha hr (by simp [covariance, regular])
  rw [F.gap_abs I] at hh
  have he : (∑ i ∈ I, ∑ j ∈ I, (regular n i j - F.covariance i j)) = 2 * F.S I := by
    simp only [F.gap_eq, S]; ring
  rw [he] at hh
  have hbound : d * F.B I ≤ F.S I / 10 := by
    refine (mul_le_mul_of_nonneg_left hsel hd₀.le).trans ?_
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hp hS.le]
  have hdef : F.S I / 5 ≤ π * (ratio I (regular n) - ratio I F.covariance) := by
    linarith only [(abs_le.mp hh).1, hbound, mul_nonneg hd₀.le hS.le]
  have hlt := pos_of_mul_pos_right ((by positivity : 0 < F.S I / 5).trans_le hdef) pi_pos.le
  refine ⟨I, hc, F.ratio_lt_angle (sub_pos.mp hlt), hS, ?_⟩
  unfold ratio at hdef
  rw [hc, ← mul_sub, ← mul_assoc] at hdef
  exact hdef

end PachSelection.FacetWeights
