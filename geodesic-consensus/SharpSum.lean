module

public import SharpSplit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
namespace GeodesicConsensus.Split
open Finset Real
open scoped Real
noncomputable section

/-- The chord with these endpoint heights has vertical displacement two.
Its angle is at least the reciprocal geometric mean of the side sizes. -/
private lemma chord {q k l a b : ℝ} (hk : 0 < k) (hl : 0 < l) (total : q = k+l)
    (lo : q * sin a = k-l-1) (hi : q * sin b = k-l+1) (order : a ≤ b) :
    (√(k*l))⁻¹ ≤ b-a := by
  let m := (b+a)/2
  let t := (b-a)/2
  have sta : m-t = a := by unfold m t; ring
  have stb : m+t = b := by unfold m t; ring
  rw [← sta,sin_sub] at lo
  rw [← stb,sin_add] at hi
  have x : q*cos m*sin t = 1 := by linarith only [lo,hi]
  have y : q*sin m*cos t = k-l := by linarith only [lo,hi]
  have small : (k-l)^2 ≤ (q*sin m)^2 := by
    rw [← y,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)])
  have bound : (q*cos m)^2 ≤ 4*(k*l) := by
    have circle : (q*sin m)^2 + (q*cos m)^2 = (k+l)^2 := by
      rw [mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one,total]
    linarith only [small,circle]
  have price : 1 ≤ (b-a)^2*(k*l) := by
    calc
      (1:ℝ) = (q*cos m)^2*(sin t)^2 := by rw [← mul_pow,x,one_pow]
      _ ≤ 4*(k*l)*t^2 := mul_le_mul bound sin_sq_le_sq (sq_nonneg _) (by positivity)
      _ = _ := by unfold t; ring
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr order) (by positivity))
  rw [one_pow,mul_pow,sq_sqrt (by positivity)]
  exact price

private def angle (q k : ℕ) := arcsin ((2*(k:ℝ)+1-q)/q)

private lemma price {q k : ℕ} (hk : 0 < k) (hl : k < q) :
    (√((k:ℝ)*(q-k:ℕ)))⁻¹ ≤ angle q k - angle q (k-1) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.trans hl
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have lp : (k:ℝ)+1 ≤ q := by exact_mod_cast hl
  unfold angle
  rw [Nat.cast_sub hk,Nat.cast_one,Nat.cast_sub hl.le]
  apply chord (q := q) (by positivity) (by linarith) (by ring)
  · rw [sin_arcsin, mul_div_cancel₀ _ hp.ne']
    · ring
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  · rw [sin_arcsin, mul_div_cancel₀ _ hp.ne']
    · ring
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  · exact arcsin_le_arcsin (div_le_div_of_nonneg_right (by linarith) hp.le)

/-- No endpoint truncation or limit is needed for the leading weight. -/
theorem sharp_sum (r : ℕ) :
    (∑ i ∈ range r, (√(((i+1:ℕ):ℝ)*(r-i:ℕ)))⁻¹) ≤ π := by
  calc
    _ ≤ ∑ i ∈ range r, (angle (r+1) (i+1) - angle (r+1) i) := by
      apply sum_le_sum; intro i hi
      rw [mem_range] at hi
      simpa only [Nat.add_sub_add_right,Nat.add_sub_cancel] using
        price (k := i+1) (q := r+1) (by omega) (by omega)
    _ = angle (r+1) r - angle (r+1) 0 := sum_range_sub _ _
    _ ≤ _ := by
      have upper : angle (r+1) r ≤ π/2 := arcsin_le_pi_div_two _
      have lower : -(π/2) ≤ angle (r+1) 0 := neg_pi_div_two_le_arcsin _
      linarith

/-- Sum the rounding charge over the same indices, including the empty sum. -/
theorem rounding_sum (r : ℕ) :
    (∑ i ∈ range r, 2 * (1/((i+1:ℕ):ℝ) + 1/((r-i:ℕ):ℝ))) ≤ 4*(1 + log r) := by
  have front : (∑ i ∈ range r, 1/((i+1:ℕ):ℝ)) = (harmonic r:ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  have back : (∑ i ∈ range r, 1/((r-i:ℕ):ℝ)) = (harmonic r:ℝ) := by
    rw [← sum_range_reflect (fun i => 1/((r-i:ℕ):ℝ)) r,← front]
    apply sum_congr rfl; intro i hi
    rw [mem_range] at hi
    rw [show r-(r-1-i) = i+1 by omega]
  rw [← mul_sum,sum_add_distrib,front,back]
  linarith only [harmonic_le_one_add_log r]

end
end GeodesicConsensus.Split
