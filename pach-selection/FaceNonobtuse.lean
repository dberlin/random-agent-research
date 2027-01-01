module

public import PlackettSimplex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι : Type} [DecidableEq ι]

/-- Shrink all off-diagonal correlations together, not just a single pair.
The original Gram need not satisfy any smallness condition. -/
theorem shrink_nonpositive {I : Finset ι} {A : ArrayOn ι} (hp : Positive I A)
    (hd : ∀ i ∈ I, A i i = 1) (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1/100) (hd₂ : d ≤ cost I A) :
    0.955 * d ≤ π * (1 - ratio I A) := by
  let t := d / cost I A
  have hc := hd₀.trans_le hd₂
  have ht : 0 ≤ t := (div_pos hd₀ hc).le
  have ht' : t ≤ 1 := (div_le_one hc).mpr hd₂
  let B := segment (diag A) A t
  have hs : ∀ i ∈ I, ∀ j ∈ I, B i j = B j i := segment_symm (diag_symm A I) hp.1 t
  have he (i : ι) (hi : i ∈ I) : B i i = 1 := by
    unfold B segment diag
    rw [ite_eq_left (rfl : i = i),hd i hi]
    ring
  have ho (i j : ι) (h : i ≠ j) : B i j = t * A i j := by simp [B,segment,diag,h]
  have hb : cost I B = d := by
    calc
      _ = t * cost I A := by
        unfold cost
        simp only [mul_sum]
        refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j; simp [Orthant.residual,he i hi,hd i hi]
        · simp [Orthant.residual,ho i j h,h,abs_mul,abs_of_nonneg ht]
      _ = _ := div_mul_cancel₀ _ hc.ne'
  have hn' (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (h : i ≠ j) : B i j ≤ 0 := by
    rw [ho i j h]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hn i hi j hj h)
  have hP := plackett ι
  have hcmp := probability_mono hP hp (positive_of_cost hs (by linarith : cost I B < 1))
    (fun i hi => (hd i hi).trans (he i hi).symm) (fun i hi j hj => by
      by_cases h : i = j
      · subst j; rw [he i hi,hd i hi]
      · rw [ho i j h]
        linarith only [mul_le_mul_of_nonpos_right ht' (hn i hi j hj h)])
  have hratio : ratio I A ≤ ratio I B := mul_le_mul_of_nonneg_left hcmp (by positivity)
  have h := deficit_estimate hP hs he hn' (hb.le.trans hd₁)
  rw [hb] at h
  linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hratio pi_pos.le]

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Finset Real Orthant
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The row test stated on each choice of `q-1` partners. -/
def PositiveRows (q : ℕ) : Prop :=
  ∀ i : ι, ∀ J : Finset ι, i ∉ J → J.card + 1 = q →
    (∑ j ∈ J, max 0 (F.x i j)) ≤ 1/2000

lemma row_cost {i : ι} {J : Finset ι} (hi : i ∉ J) :
    (∑ j ∈ J, max 0 (F.x i j)) ≤ cost (insert i J) F.covariance := by
  have h : i ∈ insert i J := mem_insert_self _ _
  refine le_trans ?_ (single_le_sum (s := insert i J)
    (f := fun k => ∑ l ∈ insert i J, |Orthant.residual F.covariance k l|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) h)
  rw [sum_insert hi]
  refine le_add_of_nonneg_of_le (abs_nonneg _) (sum_le_sum fun j hj => ?_)
  have hij : i ≠ j := by rintro rfl; exact hi hj
  rw [Orthant.residual,covariance,ite_eq_right hij,ite_eq_right hij,sub_zero,abs_neg]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- Strict comparison, with a quantitative margin, whenever one selected
Gram has large total cost. -/
theorem large_cost_angle {I : Finset ι} (hp : Positive I F.covariance)
    (hn : ∀ i j, i ≠ j → 0 ≤ F.x i j) (hc : 1/2000 ≤ cost I F.covariance)
    (hk : 4000 * I.card^2 ≤ n+1) :
    F.angle I < regularAngle I ∧
    0.000216 ≤ π * (2 : ℝ)^I.card * (regularAngle I - F.angle I) := by
  have ht : 4000 * (I.card : ℝ)^2 ≤ (n:ℝ)+1 := by exact_mod_cast hk
  have hr : cost I (regular n) ≤ 1/4000 := by
    refine (regular_cost I).trans ?_
    rw [s,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ht]
  have hs : 0 < s n := by unfold s; positivity
  have h₁ := shrink_nonpositive hp (by simp [covariance])
    (by intro i _ j _ hij; simp [covariance,hij,hn i j hij])
    (by norm_num) (by norm_num) hc
  have h₂ := deficit_estimate (plackett ι) (I := I) (A := regular n)
    (fun i _ j _ => regular_symm i j) (by simp [regular])
    (by intro i _ j _ hij; simp [regular,hij,hs.le]) (by linarith only [hr])
  have h₃ : 0.000216 ≤ π * (ratio I (regular n) - ratio I F.covariance) := by
    linarith only [h₁,(abs_le.mp h₂).2,hr]
  have h₄ := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 0.000216).trans_le h₃) pi_pos.le
  refine ⟨F.ratio_lt_angle (sub_pos.mp h₄),?_⟩
  unfold ratio at h₃
  rw [← mul_sub,← mul_assoc] at h₃
  exact h₃

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open Finset Real Orthant FacetWeights
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Failure of the positive-row hypothesis in the quadratic nonobtuse range
produces a strict witness among the actual ambient Gaussian angles. -/
theorem nonobtuse_row_failure (hqn : q ≤ n) (hk : 4000 * q^2 ≤ n+1)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) (h : ¬T.weights.PositiveRows q)
    {r : ℝ} (hr : IsLeast (T.faceAngles q) r) :
    r < benchmark hqn ∧ 0.000216 ≤ π * (2 : ℝ)^q * (benchmark hqn - r) := by
  unfold PositiveRows at h
  push Not at h
  obtain ⟨i,J,hi,hJ,hc⟩ := h
  have hI : (insert i J).card = q := by rw [card_insert_of_notMem hi,hJ]
  have hn (k l : ι) (hkl : k ≠ l) : 0 ≤ T.weights.x k l :=
    neg_nonneg.mpr ((T.dihedral_nonobtuse k l).mp (hd k l hkl))
  obtain ⟨h₁,h₂⟩ := T.weights.large_cost_angle (T.gram_positive (insert i J) (by omega)) hn
    (hc.le.trans (T.weights.row_cost hi)) (by rw [hI]; exact hk)
  have hu := T.minimum_le hqn hI
  rw [(T.minimum_isLeast hqn).unique hr,T.internalAngle_eq] at hu
  rw [benchmark_eq hqn hI]
  rw [hI] at h₂
  exact ⟨hu.trans_lt h₁,h₂.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hu _) (by positivity))⟩

end PachSelection.FacetSimplex
