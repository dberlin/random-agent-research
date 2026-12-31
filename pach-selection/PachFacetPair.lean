module

public import PachFacetSmall

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real
variable {ι : Type} [DecidableEq ι]

/-- For a covariance with nonpositive off-diagonal entries the linearized
deficit is exactly its distance to the identity in the entrywise one-norm. -/
lemma deficit_estimate (hP : Plackett ι) {I : Finset ι} {A : ArrayOn ι}
    (hs : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i) (hd : ∀ i ∈ I, A i i = 1)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) (ha : cost I A ≤ 1/100) :
    |π * (1 - ratio I A) - cost I A| ≤ 0.045 * cost I A := by
  have he (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      diag A i j - A i j = |Orthant.residual A i j| := by
    by_cases h : i = j
    · subst j; simp [diag, Orthant.residual, hd i hi]
    · simp [diag, Orthant.residual, h, abs_of_nonpos (hn i hi j hj h)]
  have hs₁ : (∑ i ∈ I, ∑ j ∈ I, (diag A i j - A i j)) = cost I A :=
    sum_congr rfl fun i hi => sum_congr rfl (he i hi)
  have hs₂ : (∑ i ∈ I, ∑ j ∈ I, |diag A i j - A i j|) = cost I A :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [he i hi j hj, abs_abs]
  have h := linear_error hP (le_refl (1/100)) hs (diag_symm A I) ha ((cost_diag I A).trans ha)
    (by simp [diag])
  rw [ratio_diag I A (by intro i hi; rw [hd i hi]; norm_num), hs₁, hs₂] at h
  norm_num at h ⊢
  exact h

/-- A single covariance edge of size `-a`. -/
def onePair (i j : ι) (a : ℝ) : ArrayOn ι := fun k l =>
  (if k = l then 1 else 0) - ((if k = i ∧ l = j then a else 0) + (if k = j ∧ l = i then a else 0))

lemma onePair_cost {I : Finset ι} {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {a : ℝ} (ha : 0 ≤ a) :
    cost I (onePair i j a) = 2 * a := by
  have he (k l : ι) : |Orthant.residual (onePair i j a) k l| =
      (if k = i ∧ l = j then a else 0) + (if k = j ∧ l = i then a else 0) := by
    unfold Orthant.residual onePair
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg]
    exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg ha le_rfl)
  unfold cost
  simp only [he, sum_add_distrib, ite_and]
  simp [hi, hj, two_mul]

lemma onePair_symm (i j : ι) (a : ℝ) (k l : ι) : onePair i j a k l = onePair i j a l k := by
  unfold onePair
  simp only [eq_comm (a := k) (b := l), and_comm (a := k = i), and_comm (a := k = j)]
  rw [add_comm]

lemma onePair_diag {i j : ι} (hne : i ≠ j) (a : ℝ) (k : ι) : onePair i j a k k = 1 := by
  by_cases h : k = i
  · subst k; simp [onePair, hne]
  · simp [onePair, h]

lemma onePair_nonpos (i j : ι) {a : ℝ} (ha : 0 ≤ a) (k l : ι) (hkl : k ≠ l) :
    onePair i j a k l ≤ 0 := by
  unfold onePair
  rw [ite_eq_right hkl, sub_nonpos]
  exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg ha le_rfl)

end PachSelection.Orthant

namespace PachSelection.FacetWeights

open Finset Real Orthant
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma covariance_le_pair {i j : ι} (hne : i ≠ j) {a : ℝ} (ha : a ≤ F.x i j)
    (hn : ∀ k l, k ≠ l → 0 ≤ F.x k l) (k l : ι) :
    F.covariance k l ≤ onePair i j a k l := by
  by_cases hkl : k = l
  · subst l; rw [onePair_diag hne]; simp [covariance]
  by_cases h : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h
    simpa [covariance, onePair, hkl] using ha
  by_cases h' : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := h'
    rw [F.symm] at ha
    simpa [covariance, onePair, hkl] using ha
  simp [covariance, onePair, hkl, h, h', hn k l hkl]

/-- A large nonobtuse pair: only a comparison to a *smaller* spike is needed.
The selected covariance can be far from the identity, but the comparison spike
and the regular covariance are both in the quantitative neighborhood. -/
theorem pair_comparison (hP : Plackett ι) {I : Finset ι} (hp : Positive I F.covariance)
    (hn : ∀ k l, k ≠ l → 0 ≤ F.x k l) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    {a : ℝ} (ha : 0 < a) (hb : 2*a ≤ 1/100) (hx : a ≤ F.x i j)
    (hr : (I.card : ℝ)^2 * s n ≤ a/4) :
    F.angle I < regularAngle I ∧ a ≤ π * (2 : ℝ)^I.card * (regularAngle I - F.angle I) := by
  let C := onePair i j a
  have hcost : cost I C = 2*a := onePair_cost hi hj ha.le
  have hsymm : ∀ k ∈ I, ∀ l ∈ I, C k l = C l k := fun k _ l _ => onePair_symm i j a k l
  have hc := hcost.le.trans hb
  have hcmp := probability_mono hP hp (positive_of_cost hsymm (by linarith : cost I C < 1))
    (fun k _ => by rw [show C k k = 1 from onePair_diag hne a k]; simp [covariance])
    (fun k _ l _ => F.covariance_le_pair hne hx hn k l)
  have hratio : ratio I F.covariance ≤ ratio I C := mul_le_mul_of_nonneg_left hcmp (by positivity)
  have h₁ := deficit_estimate hP hsymm (fun k _ => onePair_diag hne a k)
    (fun k _ l _ => onePair_nonpos i j ha.le k l) hc
  have hr' := (regular_cost I).trans hr
  have hs : 0 < s n := by unfold s; positivity
  have h₂ := deficit_estimate hP (I := I) (A := regular n) (fun k _ l _ => regular_symm k l)
    (by simp [regular]) (by intro k _ l _ hkl; simp [regular, hkl, hs.le]) (by linarith)
  have hdef : a ≤ π * (ratio I (regular n) - ratio I F.covariance) := by
    rw [hcost] at h₁
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, hr', ha,
      mul_le_mul_of_nonneg_left hratio pi_pos.le]
  refine ⟨F.ratio_lt_angle (sub_pos.mp (pos_of_mul_pos_right (ha.trans_le hdef) pi_pos.le)), ?_⟩
  unfold ratio at hdef
  rw [← mul_sub, ← mul_assoc] at hdef
  exact hdef

end PachSelection.FacetWeights
