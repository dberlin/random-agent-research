module

public import Mathlib

/-! Marginal balance under a normalized exponential change of one sampling law. -/

@[expose] public section

namespace PachSelection

open Finset Filter

variable {J : Type*} [DecidableEq J]

/-- Tilt the transversals in `A` and renormalize the sampling law, in which
`A` has probability `q`. The determinant weights `w` need not sum to one. -/
noncomputable def eventTilt (w : J → ℝ) (A : Finset J) (q t : ℝ) (j : J) : ℝ :=
  w j * Real.exp (t * (if j ∈ A then 1 else 0)) / (1 + q * (Real.exp t - 1))

@[simp] theorem eventTilt_zero (w : J → ℝ) (A : Finset J) (q : ℝ) :
    eventTilt w A q 0 = w := by
  funext j
  simp [eventTilt]

private theorem eventTilt_pos {w : J → ℝ} {q : ℝ} (hw : ∀ j, 0 < w j)
    (hq : 0 < q) (hq1 : q ≤ 1) (A : Finset J) (t : ℝ) (j : J) :
    0 < eventTilt w A q t j := by
  apply div_pos (mul_pos (hw j) (Real.exp_pos _))
  linarith only [hq1, mul_pos hq (Real.exp_pos t)]

private theorem hasDerivAt_eventTilt (w : J → ℝ) (A : Finset J) (q : ℝ) (j : J) :
    HasDerivAt (fun t => eventTilt w A q t j) (w j * ((if j ∈ A then 1 else 0) - q)) 0 := by
  have hn := ((hasDerivAt_id' (0 : ℝ)).mul_const (if j ∈ A then 1 else 0)).exp.const_mul (w j)
  have hd := (((Real.hasDerivAt_exp 0).sub_const 1).const_mul q).const_add 1
  simpa [eventTilt, mul_sub] using hn.fun_div hd (by simp)

variable [Fintype J]

private theorem sum_event_score (f : J → ℝ) (A : Finset J) (q : ℝ) :
    (∑ j, f j * ((if j ∈ A then 1 else 0) - q)) = (∑ j ∈ A, f j) - (∑ j, f j) * q := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_univ_mem]

omit [DecidableEq J] in
private theorem total_pos_of_prob {p w : J → ℝ} (hp : ∑ j, p j = 1) (hw : ∀ j, 0 < w j) :
    0 < ∑ j, w j := by
  apply sum_pos (fun j _ => hw j)
  rw [nonempty_iff_ne_empty]
  intro he
  rw [he, sum_empty] at hp
  exact zero_ne_one hp

/-- The marginal identity of Theorem 2′, §4.1. A local maximum on this
one-parameter family suffices; only normalization, not positivity, is needed for `p`. -/
theorem marginal_stationarity {p w : J → ℝ} {q : ℝ} (A : Finset J)
    (hp : ∑ j, p j = 1) (hw : ∀ j, 0 < w j) (hq : 0 < q) (hq1 : q ≤ 1)
    (hmax : IsLocalMax (fun t => (∏ j, eventTilt w A q t j ^ (2 * p j)) /
      ∑ j, eventTilt w A q t j) 0) :
    2 * (∑ j ∈ A, p j) = q + (∑ j ∈ A, w j) / (∑ j, w j) := by
  have ht := eventTilt_pos hw hq hq1 A
  have hZ (t : ℝ) := total_pos_of_prob hp (ht t)
  have hn (t : ℝ) (j : J) := Real.rpow_pos_of_pos (ht t j) (2 * p j)
  have hprod (t : ℝ) := prod_pos (s := univ) (fun j _ => hn t j)
  have hlog (t : ℝ) : Real.log ((∏ j, eventTilt w A q t j ^ (2 * p j)) /
      ∑ j, eventTilt w A q t j) =
      2 * (∑ j, p j * Real.log (eventTilt w A q t j)) - Real.log (∑ j, eventTilt w A q t j) := by
    rw [Real.log_div (hprod t).ne' (hZ t).ne', Real.log_prod (fun j _ => (hn t j).ne'), mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [Real.log_rpow (ht t j), mul_assoc]
  have hlocal : IsLocalMax (fun t => 2 * (∑ j, p j * Real.log (eventTilt w A q t j)) -
      Real.log (∑ j, eventTilt w A q t j)) 0 := by
    filter_upwards [hmax] with t htmax
    rw [← hlog t, ← hlog 0]
    exact Real.log_le_log (div_pos (hprod t) (hZ t)) htmax
  have dlog (j : J) : HasDerivAt (fun t => p j * Real.log (eventTilt w A q t j))
      (p j * ((if j ∈ A then 1 else 0) - q)) 0 := by
    have h := (hasDerivAt_eventTilt w A q j).log (ht 0 j).ne'
    simpa only [eventTilt_zero, mul_div_cancel_left₀ _ (hw j).ne'] using h.const_mul (p j)
  have dnum := (HasDerivAt.fun_sum (u := univ) (fun j _ => dlog j)).const_mul 2
  have dden := (HasDerivAt.fun_sum (u := univ) (fun j _ => hasDerivAt_eventTilt w A q j)).log
    (hZ 0).ne'
  have hzero := hlocal.hasDerivAt_eq_zero (dnum.sub dden)
  rw [eventTilt_zero, sum_event_score, sum_event_score, hp, one_mul, sub_div,
    mul_div_cancel_left₀ _ (total_pos_of_prob hp hw).ne'] at hzero
  linarith only [hzero]

/-- If the event has determinant mass `q * R`, marginal balance gives the
pointwise square-root comparison. Nonnegativity of `R` follows from the mass identity. -/
theorem marginal_sqrt_le {p w : J → ℝ} {q R : ℝ} (A : Finset J)
    (hp : ∑ j, p j = 1) (hw : ∀ j, 0 < w j) (hq : 0 < q) (hq1 : q ≤ 1)
    (hmax : IsLocalMax (fun t => (∏ j, eventTilt w A q t j ^ (2 * p j)) /
      ∑ j, eventTilt w A q t j) 0) (hmass : ∑ j ∈ A, w j = q * R) :
    q * Real.sqrt R ≤ (∑ j ∈ A, p j) * Real.sqrt (∑ j, w j) := by
  have hs := marginal_stationarity A hp hw hq hq1 hmax
  have hZ := total_pos_of_prob hp hw
  have hR : 0 ≤ R := by
    apply nonneg_of_mul_nonneg_right _ hq
    rw [← hmass]
    exact sum_nonneg (fun j _ => (hw j).le)
  have hbalance : 2 * (∑ j ∈ A, p j) * (∑ j, w j) = q * ((∑ j, w j) + R) := by
    rw [hs, hmass, add_mul, div_mul_cancel₀ _ hZ.ne', mul_add]
  have ham : 2 * Real.sqrt R * Real.sqrt (∑ j, w j) ≤ (∑ j, w j) + R := by
    nlinarith only [sq_nonneg (Real.sqrt R - Real.sqrt (∑ j, w j)), Real.sq_sqrt hR,
      Real.sq_sqrt hZ.le]
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hZ)).mp
  rw [mul_assoc (∑ j ∈ A, p j), Real.mul_self_sqrt hZ.le]
  linarith only [hbalance, mul_le_mul_of_nonneg_left ham hq.le]

end PachSelection

end
