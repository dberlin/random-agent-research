module

public import PowerDual
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalities

/-! Deleting submasses from the weighted power dual. The curvature bound is taken
at the old marginal. Hölder uses the removed marginals as weights, so one factor
of the removed mass can be extracted before applying it. -/

@[expose] public section
noncomputable section
namespace SliceCore.PowerDual
open Finset Set
open CoverEnergy (marginal marginal_nonneg marginal_mono marginal_sub marginal_le_mass
  sum_marginal_mul)

variable {a : ℝ}

private def defect (a C x : ℝ) := C / 2 * (x * x) - x ^ (a + 1)

private theorem defect_deriv (ha : 1 ≤ a) (C x : ℝ) :
    HasDerivAt (defect a C) (C * x - (a + 1) * x ^ a) x := by
  have sq := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (C / 2)
  rw [show C / 2 * (1 * x + x * 1) = C * x by ring] at sq
  have pow := Real.hasDerivAt_rpow_const (x := x) (p := a + 1) (Or.inr (by linarith))
  rw [add_sub_cancel_right] at pow
  exact sq.sub pow

private theorem defect_convex (ha : 1 ≤ a) (p : ℝ) :
    ConvexOn ℝ (Icc 0 p) (defect a ((a + 1) * a * p ^ (a - 1))) := by
  let C := (a + 1) * a * p ^ (a - 1)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => C * x - (a + 1) * x ^ a)
    (f'' := fun x => C - (a + 1) * (a * x ^ (a - 1))) ?_ ?_ ?_ ?_
  · exact fun x _ => (defect_deriv ha C x).continuousAt.continuousWithinAt
  · exact fun x _ => (defect_deriv ha C x).hasDerivWithinAt
  · intro x _
    have lin := (hasDerivAt_id' x).const_mul C
    rw [mul_one] at lin
    exact (lin.sub ((Real.hasDerivAt_rpow_const (x := x) (Or.inr ha)).const_mul
      (a + 1))).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [sub_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le (sub_nonneg.mpr ha))
      (mul_nonneg (by linarith) (zero_le_one.trans ha))

/-- The scalar Taylor estimate with both coefficients in `objective` included. -/
theorem scalar_taylor (ha : 1 ≤ a) {c p z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (hle : z ≤ p) :
    s a * (c * p ^ a * z) - (s a - 1) * (c * p ^ (a + 1) - c * (p - z) ^ (a + 1)) ≤
      (a + 1) / 2 * (c * p ^ (a - 1) * z ^ 2) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  have hp := hz.le.trans hle
  have h := (defect_convex ha p).slope_le_of_hasDerivAt
    ⟨sub_nonneg.mpr hle, sub_le_self p hz.le⟩ ⟨hp, le_rfl⟩ (sub_lt_self p hz)
    (defect_deriv ha _ p)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr (sub_lt_self p hz))] at h
  unfold defect at h
  have ha0 := zero_lt_one.trans_le ha
  rw [s, add_sub_cancel_left]
  field_simp
  linarith only [h]

variable {V : Type*} [Fintype V] {c p z : V → ℝ} {t d : ℝ}

/-- Tightness pays the entire first-order loss of mass. -/
theorem sum_taylor (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hz : 0 ≤ z) (hle : z ≤ p)
    (ht : ∑ j, c j * p j ^ a * z j = t) :
    s a * t - (s a - 1) * (energy a c p - energy a c (p - z)) ≤
      (a + 1) / 2 * ∑ j, c j * p j ^ (a - 1) * z j ^ 2 := by
  rw [← ht, energy, energy, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun j _ => scalar_taylor ha (hc j) (hz j) (hle j)

private theorem weighted_moment (ha : 1 ≤ a) {w : V → ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p)
    (ht : ∑ j, w j * p j ^ a = t) (hs : ∑ j, w j ≤ d * t) :
    ∑ j, w j * p j ^ (a - 1) ≤ d ^ (1 / a) * t := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hs
  have ht0 : 0 ≤ t := ht ▸ sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (hp j) _)
  have ha0 := zero_lt_one.trans ha
  have ham := sub_pos.mpr ha
  have hq : 1 ≤ a / (a - 1) := (le_div_iff₀ ham).mpr (by linarith)
  have hh := Real.inner_le_weight_mul_Lp_of_nonneg univ hq w (fun j => p j ^ (a - 1))
    hw (fun j => Real.rpow_nonneg (hp j) _)
  have he (j : V) : (p j ^ (a - 1)) ^ (a / (a - 1)) = p j ^ a := by
    rw [← Real.rpow_mul (hp j), mul_div_cancel₀ _ ham.ne']
  simp_rw [he] at hh
  rw [ht, show (a / (a - 1))⁻¹ = 1 - 1 / a by field_simp,
    sub_sub_cancel] at hh
  have hu := Real.rpow_le_rpow (sum_nonneg fun j _ => hw j) hs (div_pos zero_lt_one ha0).le
  refine hh.trans ((mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg ht0 _)).trans ?_)
  rcases ht0.eq_or_lt with rfl | ht0
  · rw [mul_zero, Real.zero_rpow (div_pos zero_lt_one ha0).ne', zero_mul, mul_zero]
  have hd : 0 ≤ d := by
    apply le_of_mul_le_mul_right _ ht0
    rw [zero_mul]
    exact (sum_nonneg fun j _ => hw j).trans hs
  rw [Real.mul_rpow hd ht0.le, mul_assoc, ← Real.rpow_add ht0, add_sub_cancel, Real.rpow_one]

/-- Weighted Hölder, including the square case and zero removed mass. -/
theorem sum_holder (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    (hz : 0 ≤ z) (hle : z ≤ p) (ht : ∑ j, c j * p j ^ a * z j = t)
    (hs : ∑ j, z j ≤ d * t) (hzt : ∀ j, z j ≤ t) :
    ∑ j, c j * p j ^ (a - 1) * z j ^ 2 ≤ d ^ (1 / a) * t ^ 2 := by
  have hp := hz.trans hle
  have hw : 0 ≤ fun j => c j * z j := fun j => mul_nonneg (hc j).le (hz j)
  have he : ∑ j, c j * z j * p j ^ a = t := by
    rw [← ht]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have hu : ∑ j, c j * z j ≤ d * t :=
    (sum_le_sum fun j _ => mul_le_of_le_one_left (hz j) (hc1 j)).trans hs
  have ht0 : 0 ≤ t := he ▸ sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (hp j) _)
  rw [sq t, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted_moment ha hw hp he hu) ht0)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [sq, ← mul_assoc, mul_right_comm (c j) (p j ^ (a - 1))]
  exact mul_le_mul_of_nonneg_left (hzt j) (mul_nonneg (hw j) (Real.rpow_nonneg (hp j) _))

/-- The loss bound for removed marginals, with no partition of the vertices required. -/
theorem taylor_holder (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    (hz : 0 ≤ z) (hle : z ≤ p) (ht : ∑ j, c j * p j ^ a * z j = t)
    (hs : ∑ j, z j ≤ d * t) (hzt : ∀ j, z j ≤ t) :
    s a * t - (s a - 1) * (energy a c p - energy a c (p - z)) ≤
      (a + 1) / 2 * d ^ (1 / a) * t ^ 2 := by
  rw [mul_assoc ((a + 1) / 2)]
  exact (sum_taylor ha hc hz hle ht).trans (mul_le_mul_of_nonneg_left
    (sum_holder ha hc hc1 hz hle ht hs hzt) (by linarith))

/-- On an incidence system of rank at most `d`, dropping any submass loses at
most the stated quadratic amount in the dual objective. -/
theorem Optimal.deletion_bound {E : Type*} [Fintype E] {edge : E → Finset V} {μ ν : E → ℝ}
    (h : Optimal edge a c μ) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    (hν : 0 ≤ ν) (hle : ν ≤ μ) {d : ℕ} (hd : ∀ e, (edge e).card ≤ d) :
    (∑ e, μ e) - objective edge a c (μ - ν) ≤
      (a + 1) / 2 * (d : ℝ) ^ (1 / a) * (∑ e, ν e) ^ 2 := by
  have ht : ∑ j, c j * marginal edge μ j ^ a * marginal edge ν j = ∑ e, ν e := by
    calc
      _ = ∑ j, marginal edge ν j * weight edge a c μ j :=
        sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by
        rw [sum_marginal_mul]
        apply sum_congr rfl
        intro e _
        rcases (show 0 ≤ ν e from hν e).eq_or_lt with he | he
        · rw [← he, zero_mul]
        rw [h.tight e (he.trans_le (hle e)), mul_one]
  have hs : ∑ j, marginal edge ν j ≤ (d : ℝ) * ∑ e, ν e := by
    have hm := sum_marginal_mul edge ν (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at hm
    rw [hm, mul_sum]
    exact sum_le_sum fun e _ => by
      rw [mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd e)) (hν e)
  have hb := taylor_holder ha hc hc1 (marginal_nonneg edge hν) (marginal_mono edge hle)
    ht hs (marginal_le_mass edge hν)
  rw [objective, marginal_sub, show ∑ e, (μ - ν) e = (∑ e, μ e) - ∑ e, ν e from sum_sub_distrib μ ν]
  rw [h.energy_eq_mass ha] at hb
  linarith only [hb]

#print axioms scalar_taylor
#print axioms sum_taylor
#print axioms sum_holder
#print axioms taylor_holder
#print axioms Optimal.deletion_bound

end SliceCore.PowerDual
