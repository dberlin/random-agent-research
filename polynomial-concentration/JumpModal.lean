module

public import JumpCharge

@[expose] public section

noncomputable section
namespace JumpCharge
open Finset
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [DecidableEq I] [NormedAddCommGroup E]

/-- Resample just `U`. Uniform averaging over `z` repeats every live assignment
with the same multiplicity; no choice of a smaller coordinate type is needed. -/
def overwrite (x : Cube I) (U : Finset I) (z : Cube I) : Cube I :=
  fun i => if i ∈ U then z i else x i

@[simp] theorem overwrite_self (x : Cube I) (U : Finset I) : overwrite x U x = x := by
  funext i
  simp [overwrite]

@[simp] theorem overwrite_overwrite (x : Cube I) (U : Finset I) (y z : Cube I) :
    overwrite (overwrite x U y) U z = overwrite x U z := by
  funext i
  by_cases hi : i ∈ U <;> simp [overwrite, hi]

/-- Indicator of relative movement. Common zeros never count. -/
def relativeMove (ε : ℝ) (a b : E) : ℝ :=
  if 0 < ε * max ‖a‖ ‖b‖ ∧ ε * max ‖a‖ ‖b‖ ≤ ‖a - b‖ then 1 else 0

@[simp] theorem relativeMove_self (ε : ℝ) (a : E) : relativeMove ε a a = 0 := by
  unfold relativeMove
  split
  · rename_i h
    exact (h.1.not_ge (by simpa using h.2)).elim
  · rfl

variable [Fintype I]

/-- Conditional probability of movement, holding the starting point *and* mask fixed. -/
def liveMove (P : Cube I → E) (ε : ℝ) (x : Cube I) (U : Finset I) : ℝ :=
  𝔼 z, relativeMove ε (P x) (P (overwrite x U z))

theorem liveMove_of_constant (P : Cube I → E) (ε : ℝ) (x : Cube I) (U : Finset I)
    (a : E) (hc : ∀ z, P (overwrite x U z) = a) : liveMove P ε x U = 0 := by
  have hx : P x = a := by simpa using hc x
  simp only [liveMove, hc, hx, relativeMove_self, expect_const univ_nonempty]

variable [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

theorem Poly.overwrite (hp : Poly univ d P) (x : Cube I) (U : Finset I) :
    Poly univ d (fun z => P (JumpCharge.overwrite x U z)) := by
  have he : JumpCharge.shift (fun i => if i ∈ U then some i else none)
      (JumpCharge.overwrite x U origin) = JumpCharge.overwrite x U := by
    funext z i
    by_cases hi : i ∈ U <;> simp [JumpCharge.shift, JumpCharge.overwrite, hi, origin]
  rw [← he]
  exact hp.shift _ _

/-- Mean under uniform live resampling, without any starting density. -/
def liveMean (P : Cube I → E) (x : Cube I) (U : Finset I) : E :=
  (Fintype.card (Cube I) : ℝ)⁻¹ • ∑ z, P (overwrite x U z)

def liveSigma (P : Cube I → E) (x : Cube I) (U : Finset I) : ℝ :=
  Real.sqrt (𝔼 z, ‖P (overwrite x U z) - liveMean P x U‖ ^ 2)

/-- The modal event requires a nonconstant fiber, even if its mean is zero. -/
def modal (P : Cube I → E) (r : ℝ) (x : Cube I) (U : Finset I) : ℝ :=
  if 0 < liveSigma P x U ∧ ‖liveMean P x U‖ ≤ r * liveSigma P x U then 1 else 0

@[simp] theorem liveMean_overwrite (P : Cube I → E) (x : Cube I) (U : Finset I)
    (y : Cube I) : liveMean P (overwrite x U y) U = liveMean P x U := by
  simp only [liveMean, overwrite_overwrite]

@[simp] theorem liveSigma_overwrite (P : Cube I → E) (x : Cube I) (U : Finset I)
    (y : Cube I) : liveSigma P (overwrite x U y) U = liveSigma P x U := by
  simp only [liveSigma, liveMean_overwrite, overwrite_overwrite]

@[simp] theorem modal_overwrite (P : Cube I → E) (r : ℝ) (x : Cube I) (U : Finset I)
    (y : Cube I) : modal P r (overwrite x U y) U = modal P r x U :=
  congrArg₂ (fun (c : E) (s : ℝ) => if 0 < s ∧ ‖c‖ ≤ r * s then (1 : ℝ) else 0)
    (liveMean_overwrite P x U y) (liveSigma_overwrite P x U y)

private theorem liveMean_inner (P : Cube I → E) (x : Cube I) (U : Finset I) (a : E) :
    (𝔼 z, ⟪P (overwrite x U z), a⟫) = ⟪liveMean P x U, a⟫ := by
  rw [expect_eq_sum_div_card, card_univ, liveMean, real_inner_smul_left, sum_inner,
    div_eq_inv_mul]

/-- The center `a` can in particular be the value at any fixed starting assignment. -/
theorem live_second_moment (P : Cube I → E) (x : Cube I) (U : Finset I) (a : E) :
    (𝔼 z, ‖P (overwrite x U z) - a‖ ^ 2) =
      liveSigma P x U ^ 2 + ‖liveMean P x U - a‖ ^ 2 := by
  rw [liveSigma, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  simp only [norm_sub_sq_real, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    liveMean_inner, expect_const univ_nonempty, real_inner_self_eq_norm_sq]
  ring

theorem modal_of_constant (P : Cube I → E) (r : ℝ) (x : Cube I) (U : Finset I)
    (a : E) (hc : ∀ z, P (overwrite x U z) = a) : modal P r x U = 0 := by
  have h := live_second_moment P x U a
  simp only [hc, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    expect_const univ_nonempty] at h
  have hz : liveSigma P x U = 0 := by nlinarith [sq_nonneg ‖liveMean P x U - a‖]
  simp [modal, hz]

/-- A finite Paley–Zygmund estimate at half RMS. The pointwise square below
implements Cauchy–Schwarz without a separate conditional distribution. -/
theorem poly_escape {h : Cube I → E} (hh : Poly univ d h) {H : ℝ} (hH : 0 < H)
    (h₂ : (𝔼 z, ‖h z‖ ^ 2) = H ^ 2) :
    1 / (4 * 25 ^ d) ≤ 𝔼 z, if H / 2 ≤ ‖h z‖ then (1 : ℝ) else 0 := by
  have h₄ := fourth_moment hh
  rw [h₂] at h₄
  let C := (25 : ℝ) ^ d
  have hC : 0 < C := by unfold C; positivity
  have point (z : Cube I) : 4 * C * H ^ 2 * ‖h z‖ ^ 2 ≤
      2 * C * H ^ 4 + 4 * C ^ 2 * H ^ 4 * (if H / 2 ≤ ‖h z‖ then 1 else 0) + ‖h z‖ ^ 4 := by
    split
    · linarith only [sq_nonneg (‖h z‖ ^ 2 - 2 * C * H ^ 2),
        show 0 ≤ C * H ^ 4 by positivity]
    · rename_i hsmall
      have hs : 4 * ‖h z‖ ^ 2 ≤ 2 * H ^ 2 := by nlinarith [norm_nonneg (h z)]
      linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ C * H ^ 2 by positivity),
        show 0 ≤ ‖h z‖ ^ 4 by positivity]
  have he := expect_le_expect (s := univ) fun z _ => point z
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, h₂] at he
  change 1 / (4 * C) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < 4 * C)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < C * H ^ 4 by positivity)
  change (𝔼 z, ‖h z‖ ^ 4) ≤ C * (H ^ 2) ^ 2 at h₄
  linarith only [he, h₄]

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
private theorem move_of_escape {a b : E} {H r : ℝ} (hr : 0 ≤ r) (hH : 0 < H)
    (ha : ‖a‖ ≤ (r + 1) * H) (hj : H / 2 ≤ ‖b - a‖) :
    relativeMove (1 / (2 * r + 3)) a b = 1 := by
  have hm : 0 < max ‖a‖ ‖b‖ := by
    linarith [norm_sub_le b a, le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  unfold relativeMove
  refine ite_eq_left ⟨by positivity, ?_⟩
  rw [norm_sub_rev, div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity : 0 < 2 * r + 3)).mpr
  have hb := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * (r + 1) by positivity)
  exact max_le (by linarith [norm_nonneg (b - a)]) (by linarith [norm_le_norm_sub_add b a])

/-- Every fixed starting assignment on a modal restriction has a uniform
chance to move. No conditioning argument about the law of the start is used. -/
theorem modal_escape (hp : Poly univ d P) {r : ℝ} (hr : 0 ≤ r) (x : Cube I) (U : Finset I)
    (hσ : 0 < liveSigma P x U) (hc : ‖liveMean P x U‖ ≤ r * liveSigma P x U) :
    1 / (4 * 25 ^ d) ≤ liveMove P (1 / (2 * r + 3)) x U := by
  let H := Real.sqrt (liveSigma P x U ^ 2 + ‖liveMean P x U - P x‖ ^ 2)
  have hH : 0 < H := by unfold H; positivity
  have hs : H ^ 2 = liveSigma P x U ^ 2 + ‖liveMean P x U - P x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hσH : liveSigma P x U ≤ H :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hs.symm) hH.le
  have ha : ‖P x‖ ≤ (r + 1) * H := by
    have hd : ‖P x - liveMean P x U‖ ≤ H := by
      rw [norm_sub_rev]
      exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hs.symm) hH.le
    linarith [norm_le_norm_sub_add (P x) (liveMean P x U), mul_le_mul_of_nonneg_left hσH hr]
  have hj : Poly univ d (fun z => P (overwrite x U z) - P x) := by
    simp only [sub_eq_add_neg]
    exact (hp.overwrite x U).add (.const _ _ _)
  refine (poly_escape hj hH ((live_second_moment P x U (P x)).trans hs.symm)).trans ?_
  apply expect_le_expect
  intro z _
  split
  · rename_i he
    exact (move_of_escape hr hH ha he).ge
  · unfold relativeMove
    split <;> norm_num

/-- Integrate over a starting density and a conditional mask kernel. Neither
factor needs normalization for the unnormalized comparison. -/
def maskMass (w : Cube I → ℝ) (μ f : Cube I → Finset I → ℝ) : ℝ :=
  𝔼 x, w x * ∑ U, μ x U * f x U

/-- With `w x = ‖W x‖²` of positive mean and each row of `μ` summing to one,
this is the paper's weighted probability for a conditional event `f`. -/
def maskProb (w : Cube I → ℝ) (μ f : Cube I → Finset I → ℝ) : ℝ :=
  maskMass w μ f / (𝔼 x, w x)

variable {w : Cube I → ℝ} {μ : Cube I → Finset I → ℝ} {r : ℝ}

theorem modal_mass_le (hp : Poly univ d P) (hr : 0 ≤ r) (hw : ∀ x, 0 ≤ w x)
    (hμ : ∀ x U, 0 ≤ μ x U) :
    maskMass w μ (modal P r) ≤ 4 * 25 ^ d * maskMass w μ (liveMove P (1 / (2 * r + 3))) := by
  rw [maskMass, maskMass, mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  rw [mul_sum]
  apply sum_le_sum
  intro U _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hμ x U)
  unfold modal
  split
  · rename_i h
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (4 : ℝ) * 25 ^ d)).mp
      (modal_escape hp hr x U h.1 h.2)
  · apply mul_nonneg (by positivity)
    apply expect_nonneg
    intro z _
    unfold relativeMove
    split <;> norm_num

theorem modal_prob_le (hp : Poly univ d P) (hr : 0 ≤ r) (hw : ∀ x, 0 ≤ w x)
    (hμ : ∀ x U, 0 ≤ μ x U) :
    maskProb w μ (modal P r) ≤ 4 * 25 ^ d * maskProb w μ (liveMove P (1 / (2 * r + 3))) := by
  rw [maskProb, maskProb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (modal_mass_le hp hr hw hμ) (expect_nonneg fun x _ => hw x)

/-- Transfer the relative-movement bound for fresh live resampling to the
modal bound. Any restrictions on the mask law or density needed to prove the
movement estimate belong to that estimate alone. -/
theorem modal_of_relative_movement (hp : Poly univ d P) (hd : 1 ≤ d) (hr : 0 ≤ r)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x U, 0 ≤ μ x U) {C u p : ℝ} (hC : 0 ≤ C)
    (hmove : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      maskProb w μ (liveMove P ε) ≤ C ^ d * Real.sqrt (u * p) / ε) :
    maskProb w μ (modal P r) ≤ (300 * C) ^ d * (1 + r) * Real.sqrt (u * p) := by
  have he : 1 / (2 * r + 3) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpow : (12 : ℝ) ≤ 12 ^ d := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hd
  refine (modal_prob_le hp hr hw hμ).trans ?_
  calc
    _ ≤ 4 * 25 ^ d * (C ^ d * Real.sqrt (u * p) / (1 / (2 * r + 3))) :=
      mul_le_mul_of_nonneg_left (hmove _ (by positivity) he) (by positivity)
    _ = 4 * (2 * r + 3) * ((25 * C) ^ d * Real.sqrt (u * p)) := by
      rw [div_div_eq_mul_div, div_one, mul_pow]
      ring
    _ ≤ 12 ^ d * (1 + r) * ((25 * C) ^ d * Real.sqrt (u * p)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by linarith : 4 * (2 * r + 3) ≤ 12 * (1 + r))
        (mul_le_mul_of_nonneg_right hpow (by positivity))
    _ = _ := by
      rw [show (300 : ℝ) * C = 12 * (25 * C) by ring, mul_pow (12 : ℝ)]
      ring

end JumpCharge
