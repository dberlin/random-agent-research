module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SliceCore.Block.Band
open Finset

noncomputable def stepE : ℝ := 1 / (14 * √12)
noncomputable def stepP : ℝ := 15 * stepE
noncomputable def stepM : ℝ := 13 * stepE
noncomputable def stepR : ℝ := 7 * stepE
noncomputable def stepK : ℝ := stepM / 2

/-- The two sectors of the stepped tail with lower threshold `d`, ignoring
    the threshold on the larger coordinate (the paper's `G`). -/
noncomputable def sectorLoss (d : ℝ) : ℝ :=
  max (stepP - d) 0 ^ 2 - 2 * (stepP - stepM) * max (stepR - d) 0

/-- Full triangle savings less the sector losses, before normalizing the
    sum of the three thresholds to one. -/
noncomputable def coreSaving (a b c : ℝ) : ℝ :=
  ((1 - b - c) ^ 2 + (1 - a - c) ^ 2 + (1 - a - b) ^ 2) / 2 -
    (sectorLoss a + sectorLoss b + sectorLoss c)

/-- Combined sector saving on `E_t` (the paper's `F_t`). -/
noncomputable def tailSaving (t b c : ℝ) : ℝ :=
  if b + c ≤ t then t ^ 2 - t * (b + c) + b ^ 2 + c ^ 2
  else max (t - b) 0 ^ 2 + max (t - c) 0 ^ 2

/-- Remove the notch and the inner triangle from `E_p`. -/
noncomputable def steppedSaving (b c : ℝ) : ℝ :=
  tailSaving stepP b c - (2 * stepE + max (b + c - stepM) 0) *
    (max (stepR - b) 0 + max (stepR - c) 0) - tailSaving stepK b c

noncomputable def shellSaving (t b c : ℝ) : ℝ :=
  tailSaving t b c - tailSaving (t / 2) b c

noncomputable def dyadicWidth (i : ℕ) : ℝ := stepK / 2 ^ i

private theorem stepE_pos : 0 < stepE := by
  unfold stepE
  positivity

private theorem stepE_sq : stepE ^ 2 = 1 / 2352 := by
  rw [stepE, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem stepP_le : stepP ≤ 1 / 3 := by
  unfold stepP
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, stepE_sq]
  norm_num

private theorem loss_zero {d : ℝ} (hd : stepP ≤ d) : sectorLoss d = 0 := by
  have hr : stepR ≤ d := by
    unfold stepP at hd
    unfold stepR
    linarith only [hd, stepE_pos]
  rw [sectorLoss, max_eq_right (sub_nonpos.mpr hd), max_eq_right (sub_nonpos.mpr hr)]
  ring

private theorem loss_le_sq (d : ℝ) : sectorLoss d ≤ (1 / 3 - d) ^ 2 := by
  rcases le_total stepP d with hd | hd
  · rw [loss_zero hd]
    exact sq_nonneg _
  rw [sectorLoss, max_eq_left (sub_nonneg.mpr hd)]
  refine (sub_le_self _ (mul_nonneg ?_ (le_max_right _ _))).trans ?_
  · unfold stepP stepM
    linarith only [stepE_pos]
  · exact pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_right stepP_le d) 2

/-- The two quadratic pieces of `G` lie below the same envelope.
    The only tight irrational comparison is `2/97 ≤ e`. -/
theorem sector_loss_bound {d : ℝ} (hd : 0 ≤ d) :
    sectorLoss d ≤ 3 / 4 * (1 / 3 - d) ^ 2 + stepE ^ 2 := by
  have he : (2 : ℝ) / 97 ≤ stepE :=
    le_of_sq_le_sq (by rw [stepE_sq]; norm_num) stepE_pos.le
  have small (x : ℝ) (hx : 0 ≤ x) (hr : x ≤ stepR) :
      (stepP - x) ^ 2 - 2 * (stepP - stepM) * (stepR - x) ≤
        3 / 4 * (1 / 3 - x) ^ 2 + stepE ^ 2 := by
    unfold stepP stepM stepR at *
    have h := mul_nonpos_of_nonneg_of_nonpos hx
      (show x / 4 + 1 / 2 - 26 * stepE ≤ 0 by linarith only [hr, he])
    nlinarith only [h, stepE_sq]
  rcases le_total stepP d with hp | hp
  · rw [loss_zero hp]
    positivity
  rw [sectorLoss, max_eq_left (sub_nonneg.mpr hp)]
  rcases le_total d stepR with hr | hr
  · rw [max_eq_left (sub_nonneg.mpr hr)]
    exact small d hd hr
  rw [max_eq_right (sub_nonpos.mpr hr)]
  have base := small stepR (by unfold stepR; linarith only [stepE_pos]) le_rfl
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
    (show (d + stepR) / 4 + 1 / 2 - 30 * stepE ≤ 0 by
      unfold stepP at hp
      unfold stepR
      linarith only [he, hp])
  simp only [stepP, stepR] at base h ⊢
  nlinarith only [base, h]

/-- Enlarging the largest dimension to saturate the simplex can pay for
    its entire loss, even if initially all three dimensions are below `p`. -/
private theorem largest_loss {a b c : ℝ} (hc : 0 ≤ c) (hba : b ≤ a) (hcb : c ≤ b)
    (hs : a + b + c ≤ 1) : sectorLoss a ≤ (1 - a - b - c) * (1 - a) := by
  rcases le_total a (1 / 3) with ha | ha
  · refine (loss_le_sq a).trans ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [loss_zero (stepP_le.trans ha)]
  exact mul_nonneg (by linarith) (by linarith)

/-- Core guarantee for sorted thresholds, with no saturation hypothesis. -/
theorem core_saving {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hs : a + b + c ≤ 1) : 1 / 6 - stepE ^ 2 ≤ coreSaving a b c := by
  have ha := largest_loss hc hba hcb hs
  unfold coreSaving
  rcases le_total stepP b with hb | hb
  · rw [loss_zero hb]
    nlinarith only [ha, sector_loss_bound hc, sq_nonneg (b - (1 - b - c))]
  · have h := mul_nonneg (sub_nonneg.mpr (hb.trans stepP_le))
      (sub_nonneg.mpr (hcb.trans (hb.trans stepP_le)))
    nlinarith only [ha, loss_le_sq b, loss_le_sq c, h, sq_nonneg stepE]

private theorem pos_sq_le (x : ℝ) : max x 0 ^ 2 ≤ x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg x

/-- In either branch of the sector integral, the inner tail costs at
    most the two positive-part squares. -/
theorem tail_saving_le (t : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    tailSaving t b c ≤ max (t - b) 0 ^ 2 + max (t - c) 0 ^ 2 := by
  unfold tailSaving
  split
  next h =>
    rw [max_eq_left (show 0 ≤ t - b by linarith), max_eq_left (show 0 ≤ t - c by linarith)]
    nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr h)]
  next => exact le_rfl

/-- The lower bound does not require the inner tail to be relevant. -/
theorem dyadic_saving {t b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ t) :
    t ^ 2 / 2 ≤ shellSaving t b c := by
  have ht : 0 ≤ t := by linarith
  unfold shellSaving
  rw [tailSaving, ite_eq_left hs]
  rcases le_total (b + c) (t / 2) with h | h
  · rw [tailSaving, ite_eq_left h]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]
  · have inner := (tail_saving_le (t / 2) hb hc).trans
      (add_le_add (pos_sq_le _) (pos_sq_le _))
    nlinarith only [inner, mul_nonneg ht (sub_nonneg.mpr h)]

private noncomputable def stepGain (d : ℝ) : ℝ :=
  max (d - stepK) 0 ^ 2 - 2 * stepE * max (d - stepR) 0

private theorem gain_eq {d : ℝ} (hd : stepR ≤ d) :
    stepGain d = (d - stepR - stepE / 2) ^ 2 := by
  have hk : stepK ≤ d := by
    unfold stepR at hd
    unfold stepK stepM
    linarith only [stepE_pos, hd]
  rw [stepGain, max_eq_left (sub_nonneg.mpr hk), max_eq_left (sub_nonneg.mpr hd)]
  unfold stepK stepM stepR
  ring

private theorem gain_nonneg (d : ℝ) : 0 ≤ stepGain d := by
  rcases le_total stepR d with hd | hd
  · rw [gain_eq hd]
    exact sq_nonneg _
  rw [stepGain, max_eq_right (sub_nonpos.mpr hd), mul_zero, sub_zero]
  exact sq_nonneg _

private theorem gain_identity (d : ℝ) :
    d ^ 2 - stepP * d - max (stepK - d) 0 ^ 2 - 2 * stepE * max (stepR - d) 0 =
      stepGain d - stepK ^ 2 - 2 * stepE * stepR := by
  have hR : max (stepR - d) 0 = max (d - stepR) 0 + (stepR - d) := by
    rcases le_total stepR d with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
  rw [stepGain, hR]
  rcases le_total stepK d with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    unfold stepK stepM stepP
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    unfold stepK stepM stepP
    ring

/-- The mixed case is the only one requiring the full `3e²/4` allowance. -/
private theorem notch_loss {b c : ℝ} (hcb : c ≤ b) :
    max (b + c - stepM) 0 * (max (stepR - b) 0 + max (stepR - c) 0) ≤
      stepGain b + stepGain c + 3 / 4 * stepE ^ 2 := by
  have hg := gain_nonneg b
  have hh := gain_nonneg c
  rcases le_total (b + c) stepM with hs | hs
  · rw [max_eq_right (sub_nonpos.mpr hs), zero_mul]
    positivity
  rw [max_eq_left (sub_nonneg.mpr hs)]
  rcases le_total stepR c with hc | hc
  · rw [max_eq_right (sub_nonpos.mpr (hc.trans hcb)), max_eq_right (sub_nonpos.mpr hc),
      add_zero, mul_zero]
    positivity
  rw [max_eq_left (sub_nonneg.mpr hc)]
  rcases le_total b stepR with hb | hb
  · rw [max_eq_left (sub_nonneg.mpr hb)]
    unfold stepM stepR
    nlinarith only [hg, hh, sq_nonneg (b + c - 27 * stepE / 2), sq_nonneg stepE]
  rw [max_eq_right (sub_nonpos.mpr hb), gain_eq hb]
  unfold stepR stepM
  nlinarith only [hh, sq_nonneg (b - 7 * stepE - (stepE + (7 * stepE - c)) / 2),
    sq_nonneg (7 * stepE - c - stepE)]

theorem stepped_saving {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hs : b + c ≤ stepP) :
    stepP ^ 2 / 2 - 3 / 4 * stepE ^ 2 ≤ steppedSaving b c := by
  have hconst : stepP ^ 2 / 2 = 2 * stepK ^ 2 + 4 * stepE * stepR := by
    unfold stepP stepK stepM stepR
    ring
  unfold steppedSaving
  rw [tailSaving, ite_eq_left hs]
  nlinarith only [tail_saving_le stepK (hc.trans hcb) hc, gain_identity b, gain_identity c,
    notch_loss hcb, hconst]

private theorem width_succ (i : ℕ) : dyadicWidth (i + 1) = dyadicWidth i / 2 := by
  rw [dyadicWidth, dyadicWidth, pow_succ, div_div]

/-- Different failures may attain the worst savings at different stages. -/
theorem shell_sum (n : ℕ) (u v : ℕ → ℝ)
    (h : ∀ i < n, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ dyadicWidth i) :
    2 / 3 * stepK ^ 2 ≤
      (∑ i ∈ range n, shellSaving (dyadicWidth i) (u i) (v i)) + 2 / 3 * dyadicWidth n ^ 2 := by
  induction n with
  | zero => simp [dyadicWidth]
  | succ n ih =>
    obtain ⟨hu, hv, hs⟩ := h n (Nat.lt_succ_self n)
    rw [sum_range_succ, width_succ]
    nlinarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), dyadic_saving hu hv hs]

/-- Theorem 18, starting from sector areas. The last term is the exact
    allowance for the omitted dyadic tail. Each portion has its own thresholds. -/
theorem step_area {a b c x y : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hs : a + b + c ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x) (hp : x + y ≤ stepP)
    (n : ℕ) (u v : ℕ → ℝ)
    (h : ∀ i < n, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ dyadicWidth i) :
    2 / 9 + 11 / 3136 ≤ coreSaving a b c + steppedSaving x y +
      (∑ i ∈ range n, shellSaving (dyadicWidth i) (u i) (v i)) + 2 / 3 * dyadicWidth n ^ 2 := by
  have price : 1 / 6 - stepE ^ 2 + (stepP ^ 2 / 2 - 3 / 4 * stepE ^ 2) +
      2 / 3 * stepK ^ 2 = 2 / 9 + 11 / 3136 := by
    unfold stepP stepK stepM
    nlinarith only [stepE_sq]
  linarith only [price, core_saving hc hcb hba hs, stepped_saving hy hyx hp, shell_sum n u v h]

/-- At cutoff `t L ≤ 1`, scaling by `L²` costs at most `2/3` per layer.
    The second equality converts the retained fraction to the leading coefficient. -/
theorem step_area_cost {L t saved : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (stop : t * L ≤ 1)
    (hs : 2 / 9 + 11 / 3136 ≤ saved + 2 / 3 * t ^ 2) :
    (3 / 2 - saved) * L ^ 2 ≤ 35965 / 42336 * (3 / 2 * L ^ 2) + 2 / 3 ∧
      (35965 : ℝ) / 42336 * (12 / 35) = 7193 / 24696 := by
  constructor
  · have h := pow_le_pow_left₀ (mul_nonneg ht hL) stop 2
    nlinarith only [h, mul_le_mul_of_nonneg_right hs (sq_nonneg L)]
  · norm_num

#check core_saving
#print axioms core_saving
#check stepped_saving
#print axioms stepped_saving
#check dyadic_saving
#print axioms dyadic_saving
#check step_area
#print axioms step_area
#check step_area_cost
#print axioms step_area_cost
end SliceCore.Block.Band
