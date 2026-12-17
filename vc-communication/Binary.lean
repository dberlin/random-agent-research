module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace VC
noncomputable section
open Real

/-- Row energy after splitting a cube on its first bit. -/
def pair (k a b : ℝ) := k * (a+b)^2 + 4 * (a-b)^2

theorem pair_mono {k a b c d : ℝ} (hk : 4 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) : pair k a b ≤ pair k c d := by
  have eq (x y : ℝ) : pair k x y = (k+4)*(x^2+y^2)+2*(k-4)*(x*y) := by unfold pair; ring
  rw [eq, eq]
  have hk' : 0 ≤ k-4 := by linarith
  have hc := ha.trans hac
  gcongr

theorem pair_scale (k a b t : ℝ) : pair k (a*t) (b*t) = pair k a b * t^2 := by
  unfold pair; ring

private theorem tangent {x q δ : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ δ) (ht : q+δ = 1)
    (hd' : 2*δ ≤ 1) : x^q ≤ (1-2*δ)*x + 2*δ*√x := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1-2*δ)
    (by linarith : 0 ≤ 2*δ) hx (sqrt_nonneg x) (by ring)
  rw [sqrt_eq_rpow, ← Real.rpow_mul hx, ← Real.rpow_add' hx (by linarith : 1-2*δ+1/2*(2*δ) ≠ 0),
    show 1-2*δ+1/2*(2*δ) = q by linarith] at h
  rw [sqrt_eq_rpow]; exact h

private theorem normalized {x y q δ k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=2)
    (hd : 0 ≤ δ) (ht : q+δ = 1) (hd' : 2*δ ≤ 1) (hk : 4 ≤ k) (hkd : 16 ≤ k*δ) :
    pair k (x^q) (y^q) ≤ 4*k := by
  refine (pair_mono hk (by positivity) (by positivity) (tangent hx hd ht hd') (tangent hy hd ht hd')).trans ?_
  let u := √x
  let v := √y
  have ux : u^2 = x := sq_sqrt hx
  have vy : v^2 = y := sq_sqrt hy
  have hu : 0 ≤ u := sqrt_nonneg _
  have hv : 0 ≤ v := sqrt_nonneg _
  have huv : u+v ≤ 2 := by nlinarith [sq_nonneg (u-v)]
  let g := 2-(u+v)
  have hg : 0 ≤ g := by unfold g; linarith
  let a := (1-2*δ)*x+2*δ*u
  let b := (1-2*δ)*y+2*δ*v
  have sum : a+b = 2-2*δ*g := by unfold a b g; linear_combination (1-2*δ)*hs
  have diff : a-b = (u-v)*((1-2*δ)*(u+v)+2*δ) := by
    unfold a b; rw [← ux, ← vy]; ring
  have hc : 0 ≤ 1-2*δ := by linarith
  have he : (1-2*δ)*(u+v)+2*δ ≤ 2 := by nlinarith
  have hdif : (a-b)^2 ≤ 16*g := by
    rw [diff, mul_pow]
    have hl : (u-v)^2 ≤ 4*g := by unfold g; nlinarith [sq_nonneg (2-(u+v))]
    exact (mul_le_mul hl (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hab : 0 ≤ a+b := by unfold a b; positivity
  have hab' : a+b ≤ 2 := by rw [sum]; exact sub_le_self _ (by positivity)
  have base : (a+b)^2 ≤ 4-4*δ*g := by nlinarith [mul_le_mul_of_nonneg_left hab' hab]
  change k*(a+b)^2+4*(a-b)^2 ≤ 4*k
  linarith only [mul_le_mul_of_nonneg_left base (by linarith : 0 ≤ k), hdif, mul_le_mul_of_nonneg_right hkd hg]

theorem binary_energy {a b q δ k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (ht : q+δ = 1) (hd' : 2*δ ≤ 1) (hk : 4 ≤ k) (hkd : 16 ≤ k*δ) :
    pair k (a^q) (b^q) ≤ k * ((2:ℝ)^δ)^2 * ((a+b)^q)^2 := by
  have hq : 0 < q := by linarith
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have z : a = 0 := by linarith
    have w : b = 0 := by linarith
    simp [z,w,pair,Real.zero_rpow hq.ne']
  let t := (a+b)/2
  have ht' : 0 < t := by unfold t; positivity
  have aux := normalized (div_nonneg ha ht'.le) (div_nonneg hb ht'.le)
    (by rw [← add_div]; exact (div_eq_iff ht'.ne').mpr (by unfold t; ring)) hd ht hd' hk hkd
  have sc := mul_le_mul_of_nonneg_right aux (sq_nonneg (t^q))
  rw [← pair_scale, ← Real.mul_rpow (by positivity) ht'.le, ← Real.mul_rpow (by positivity) ht'.le,
    div_mul_cancel₀ _ ht'.ne', div_mul_cancel₀ _ ht'.ne'] at sc
  refine sc.trans_eq ?_
  have ident : (2:ℝ)^δ * (a+b)^q = 2*t^q := by
    rw [show a+b = 2*t by unfold t; ring, Real.mul_rpow (by norm_num) ht'.le,
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_comm δ q, ht, Real.rpow_one]
  rw [mul_assoc k, ← mul_pow, ident]; ring
end
end VC
