module

public import MoveTail

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] {ε : ℝ}

def cost (ε : ℝ) (a b : E) := min 1 (D a b / ε^2)

theorem cost_nonneg (ε : ℝ) (a b : E) : 0 ≤ cost ε a b :=
  le_min zero_le_one (div_nonneg (D_nonneg _ _) (sq_nonneg _))

theorem cost_pay (a b : E) : ‖a‖ ^ 2 * cost ε a b ≤ (1/ε^2) * ‖a-b‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)).trans ?_
  rw [← D_cancel, one_div, div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg ‖b‖) :
    ‖a‖^2 ≤ ‖a‖^2+‖b‖^2) (mul_nonneg (D_nonneg a b) (inv_nonneg.mpr (sq_nonneg ε)))
  linarith only [h]

theorem move_le_cost (a b : E) (hε : 0 < ε) : relativeMove ε a b ≤ 2 * cost ε a b := by
  unfold relativeMove
  split
  · rename_i h
    have hm : 0 < max ‖a‖ ‖b‖ := pos_of_mul_pos_right h.1 hε.le
    have hd : 0 < ‖a‖^2 + ‖b‖^2 := by
      rcases le_total ‖a‖ ‖b‖ with hl|hl
      · rw [max_eq_right hl] at hm; positivity
      · rw [max_eq_left hl] at hm; positivity
    have hj := (sq_le_sq₀ h.1.le (norm_nonneg _)).mpr h.2
    rw [mul_pow] at hj
    have hk : ‖a‖^2+‖b‖^2 ≤ 2*(max ‖a‖ ‖b‖)^2 := by
      linarith [(sq_le_sq₀ (norm_nonneg _) hm.le).mpr (le_max_left ‖a‖ ‖b‖),
        (sq_le_sq₀ (norm_nonneg _) hm.le).mpr (le_max_right ‖a‖ ‖b‖)]
    rw [cost, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min (by norm_num) ?_
    rw [D, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ hd]
    linarith only [hj, mul_le_mul_of_nonneg_left hk (sq_nonneg ε)]
  · exact mul_nonneg (by norm_num) (cost_nonneg _ _ _)

/-- Tensor power exponent and the quantitative comparison at every distance. -/
theorem tensor_cost (a b : E) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let r := (1-D a b/2)^⌈1/ε^2⌉₊
    0 ≤ r ∧ r ≤ 1 ∧ cost ε a b ≤ 4*(1-r) ∧ 1-r ≤ cost ε a b := by
  let s := D a b/2
  let m := ⌈1/ε^2⌉₊
  have hs : 0 ≤ s := div_nonneg (D_nonneg _ _) (by norm_num)
  have hs' : s ≤ 1 := by unfold s; linarith [D_le_two a b]
  have h1 := sub_nonneg.mpr hs'
  have hm : 1/ε^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ 2 * (1/ε^2) := by
    have h : 1 ≤ 1/ε^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith [show (m : ℝ) < 1/ε^2 + 1 from Nat.ceil_lt_add_one (by positivity)]
  let r := (1-s)^m
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := pow_le_one₀ h1 (by linarith)
  refine ⟨hr,hr',?_,le_min (by linarith only [hr]) ?_⟩
  · have hprod : (1+m*s)*r ≤ 1 := calc
      _ ≤ (1+s)^m*(1-s)^m := mul_le_mul_of_nonneg_right
        (one_add_mul_le_pow (by linarith : -2 ≤ s) m) hr
      _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith)
    change min 1 (D a b / ε^2) ≤ 4 * (1-r)
    by_cases hr2 : r ≤ 1/2
    · exact (min_le_left ..).trans (by linarith)
    · refine (min_le_right ..).trans ?_
      rw [show D a b / ε^2 = 2*s*(1/ε^2) by unfold s; ring]
      linarith only [hprod, mul_le_mul_of_nonneg_left hm hs,
        mul_le_mul_of_nonneg_left (le_of_not_ge hr2) (show 0 ≤ m*s by positivity)]
  · change 1-r ≤ D a b / ε^2
    rw [show D a b / ε^2 = 2*s*(1/ε^2) by unfold s; ring]
    have hb : 1 + m*(-s) ≤ r := by
      unfold r; rw [sub_eq_add_neg]; exact one_add_mul_le_pow (by linarith) m
    linarith only [hb, mul_le_mul_of_nonneg_right hm' hs]

variable {I F : Type*} [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d k : ℕ} {p τ : ℝ}
  {P : Cube I → E} {W : Cube I → F}

theorem double_jump (P : Cube I → E) (x : Cube I) (H : Finset I) :
    (𝔼 z, 𝔼 y, ‖P (overwrite x H z) - P (overwrite x H y)‖^2) = 2 * liveSigma P x H ^ 2 := by
  have he (z : Cube I) : (𝔼 y, ‖P (overwrite x H z) - P (overwrite x H y)‖^2) =
      liveSigma P x H ^ 2 + ‖P (overwrite x H z) - liveMean P x H‖ ^ 2 := by
    simp_rw [norm_sub_rev (P (overwrite x H z)),live_second_moment]
  simp only [he, expect_add_distrib, expect_const univ_nonempty, liveSigma,
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _), two_mul]

def liveCost (P : Cube I → E) (ε : ℝ) (H : Finset I) (x : Cube I) :=
  𝔼 y, cost ε (P x) (P (overwrite x H y))

theorem paid_cost (P : Cube I → E) (ε : ℝ) : Paid P (1/ε^2) (liveCost P ε) where
  bounds H x := ⟨expect_nonneg fun _ _ => cost_nonneg _ _ _,
    (expect_le_expect (g := fun _ => (1 : ℝ)) fun _ _ => min_le_left ..).trans_eq
      (expect_const univ_nonempty _)⟩
  vanish H x hc z := by simp [liveCost, hc, cost]
  cost H x := by
    simp only [liveCost, overwrite_overwrite, mul_expect]
    have h := expect_le_expect (s := univ) fun z _ => expect_le_expect (s := univ) fun y _ =>
      cost_pay (ε := ε) (P (overwrite x H z)) (P (overwrite x H y))
    refine h.trans ?_
    simp only [← mul_expect, double_jump]
    exact mul_le_mul_of_nonneg_left (by linarith [poincare P x H, sq_nonneg (liveSigma P x H)])
      (by positivity)

theorem iid_cost (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1) :
    iid W p (liveCost P ε) ≤ C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p) / ε * size W := by
  have hv : 1 ≤ 1/ε^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  refine ((paid_cost P ε).transfer hp hd hv hw h h').trans_eq ?_
  rw [← mul_div_assoc, mul_one, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le, mul_div_assoc]

def fraction (P : Cube I → E) (H : Finset I) (x : Cube I) :=
  liveSigma P x H ^ 2 / (𝔼 z, ‖P (overwrite x H z)‖ ^ 2)

theorem paid_fraction (P : Cube I → E) (hτ : 0 < τ) :
    Paid P (1/τ) (fun H x => if τ ≤ fraction P H x then 1 else 0) where
  bounds H x := by split <;> norm_num
  vanish H x hc z := by simp [fraction, hc, hτ.not_ge]
  cost H x := by
    simp only [fraction,liveSigma_overwrite,overwrite_overwrite]
    have he := poincare P x H
    have hs := sq_nonneg (liveSigma P x H)
    let m := 𝔼 z, ‖P (overwrite x H z)‖ ^ 2
    rw [← expect_mul]
    split
    · rename_i ht
      have hm : 0 < m := lt_of_le_of_ne (expect_nonneg fun _ _ => sq_nonneg _) (by
        intro hz; change τ ≤ liveSigma P x H ^ 2 / m at ht; rw [← hz, div_zero] at ht; linarith)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ]
      linarith [(le_div_iff₀ hm).mp ht]
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (by linarith)

theorem iid_fraction (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    iid W p (fun H x => if τ ≤ fraction P H x then 1 else 0) / size W ≤
      C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p/τ) := by
  have hc := C_pos
  apply normalize (by positivity)
  have hv : 1 ≤ 1/τ := (le_div_iff₀ hτ).mpr (by linarith)
  simpa only [← mul_div_assoc,mul_one] using (paid_fraction P hτ).transfer hp hd hv hw h h'

end Move
#print axioms Move.iid_cost
#print axioms Move.iid_fraction
