module
public import LinearExpansion

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {T A : Type} [Fintype T] [Fintype A] {k t : ℕ}

/-- Extrapolating from 16/q instead of a multiple of D⁻² avoids a loss in k. -/
theorem noise_zero (c : (T → A) → ℝ) {f : Row T A → ℝ}
    (h : Deg (ordinary _).coord (3 * (k * 2^t)) f) {δ : ℝ} (v : 0 < δ)
    (b : ∀ p : ℝ, 0 < p → p ≤ 1 → 16 ≤ (alphabet t : ℝ)*p →
      |∑ x, c x * ∑ z, spread p x z * f z| ≤ δ) :
    |∑ x, c x * ∑ z, spread 0 x z * f z| ≤ δ * Real.exp (36*k/4096) := by
  let s : ℝ := 4096 * 2^t
  have hs : 96 ≤ s := by
    have e : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    unfold s; linarith
  have pos : 0 < s := by linarith
  have sq : (alphabet t : ℝ) = s^2 := by
    unfold alphabet s
    rw [mul_comm 2 (t+12), pow_mul, pow_add]
    push_cast; ring
  let r := 1 + 12/s
  have hr : 1 < r := by unfold r; linarith [show 0 < 12/s by positivity]
  have hm : 16/s^2 ≤ 1/2 := by field_simp; nlinarith
  have reach : 4*(16/s^2) ≤ (r-1)^2/(2*r) := by
    have rp : 0 < r := by linarith
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*r)]
    unfold r; field_simp; linarith
  have upper : r^(3 * (k * 2^t)) ≤ Real.exp (36*k/4096) := by
    calc
      _ ≤ (Real.exp (12/s))^(3 * (k * 2^t)) := by
        apply pow_le_pow_left₀ (by linarith); unfold r; rw [add_comm]; exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; unfold s; field_simp; ring
  rw [mul_comm δ]
  refine (planted_extrapolate c h v (by positivity : (0:ℝ) ≤ 16/s^2) hm hr reach ?_).trans
    (mul_le_mul_of_nonneg_right upper v.le)
  intro p hp hu
  apply b p (lt_of_lt_of_le (by positivity) hp) hu
  rw [sq, mul_comm]; exact (div_le_iff₀ (by positivity : (0:ℝ) < s^2)).mp hp

#check noise_zero
#print axioms noise_zero
end
end PartialComposition.Secret.Linear
