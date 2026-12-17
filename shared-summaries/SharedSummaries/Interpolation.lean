module

public import SharedSummaries.Fourier
public import SharedSummaries.GridSpacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Discrete interpolation on a dyadic grid, with separated prime-denominator samples. -/
@[expose] public section
namespace SharedSummaries
noncomputable section
open Finset
namespace Grid

/-- Normalized one-sided Dirichlet kernel. -/
def kernel (N : ℕ) (x : ℝ) : ℂ := (∑ n ∈ range N, phase (n*x)) / (N:ℂ)

private theorem kernel_unit {N : ℕ} (hN : 0 < N) (x : ℝ) : ‖kernel N x‖ ≤ 1 := by
  rw [kernel, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0:ℝ) < N)]
  apply (norm_sum_le _ _).trans
  simp [norm_phase]

private theorem kernel_geom {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖kernel N x‖ * (N * ‖phase x - 1‖) ≤ 2 := by
  have eq : kernel N x * N * (phase x - 1) = phase x ^ N - 1 := by
    rw [kernel, div_mul_cancel₀ _ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)]
    simp_rw [phase_mul]
    exact geom_sum_mul _ _
  rw [← mul_assoc, ← Complex.norm_natCast, ← norm_mul, ← norm_mul, eq]
  apply (norm_sub_le _ _).trans
  norm_num [norm_pow, norm_phase]

private theorem phase_fract (x : ℝ) : phase x = phase (Int.fract x) := by
  have h : phase ⌊x⌋ = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I ⌊x⌋ using 2
    push_cast; ring
  calc
    _ = phase (Int.fract x + ⌊x⌋) := by rw [Int.fract_add_floor]
    _ = _ := by rw [phase_add, h, mul_one]

private theorem chord (x : ℝ) :
    4 * min (Int.fract x) (1-Int.fract x) ≤ ‖phase x - 1‖ := by
  let y := Int.fract x
  let z := min y (1-y)
  have hz : 0 ≤ z := le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
  have hhalf : z ≤ 1/2 := by
    have h1 : z ≤ y := min_le_left _ _
    have h2 : z ≤ 1-y := min_le_right _ _
    linarith
  have hsin : Real.sin (Real.pi*z) = Real.sin (Real.pi*y) := by
    unfold z
    rcases le_total y (1-y) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mul_sub, mul_one, Real.sin_pi_sub]
  have hs := Real.mul_le_sin (show 0 ≤ Real.pi*z by positivity) (by
    linarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le])
  rw [hsin, show 2/Real.pi * (Real.pi*z) = 2*z by field_simp] at hs
  rw [phase_fract, phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, show 2*Real.pi*Int.fract x/2 = Real.pi*y by unfold y; ring]
  exact le_trans (by linarith only [hs]) (le_abs_self _)

/-- The bin weight bounds the kernel even for samples exactly on a grid point. -/
theorem kernel_le_weight {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖kernel N x‖ ≤ weight N (bin N x) := by
  have step (i : ℕ) (hi : (i:ℝ) ≤ N * min (Int.fract x) (1-Int.fract x)) :
      ‖kernel N x‖ ≤ 2 / ((i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity : 0 < (i:ℝ)+1)]
    have h4 : 4*(i:ℝ) ≤ N * ‖phase x-1‖ := by
      linarith only [hi, mul_le_mul_of_nonneg_left (chord x) (Nat.cast_nonneg N)]
    have h := (mul_le_mul_of_nonneg_left h4 (norm_nonneg (kernel N x))).trans (kernel_geom hN x)
    linarith only [h, kernel_unit hN x]
  unfold weight
  rcases le_total (Int.fract x) (1-Int.fract x) with h|h
  · refine le_add_of_le_of_nonneg (step _ ?_) (by positivity)
    rw [min_eq_left h]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  · refine le_add_of_nonneg_of_le (by positivity) (step _ ?_)
    have hi := bin_lt hN x
    rw [min_eq_right h, Nat.cast_sub (by omega : bin N x ≤ N-1),
      Nat.cast_sub hN, Nat.cast_one]
    unfold bin
    linarith only [Nat.lt_floor_add_one ((N:ℝ) * Int.fract x)]

/-- Each column of the interpolation matrix has logarithmic absolute sum. -/
theorem kernel_sum {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖kernel (2^(2*b)) ((j:ℝ)/p - t)‖) ≤ 16*(b:ℝ) := by
  refine le_trans ?_ (sum_weight hb (s := primes b) (fun p hp => ?_) t)
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => kernel_le_weight (by positivity) _
  · obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    exact ⟨hp₂, (mem_Ico.mp hp₁).2⟩

/-- The corresponding row bound uses separation of the grid itself. -/
theorem kernel_grid_sum {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    (∑ k ∈ range (2^(2*b)), ‖kernel (2^(2*b)) (t - (k:ℝ)/2^(2*b))‖) ≤ 16*(b:ℝ) := by
  have h := grid_sum_weight hb t
  push_cast at h
  exact le_trans (sum_le_sum fun _ _ => kernel_le_weight (by positivity) _) h

private theorem interpolate_phase {N m : ℕ} (hm : m < N) (x : ℝ) :
    phase (m*x) = ∑ k ∈ range N, phase (m*((k:ℝ)/N)) * kernel N (x - (k:ℝ)/N) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hm
  have inner (n : ℕ) (hn : n ∈ range N) :
      (∑ k ∈ range N, phase (m*((k:ℝ)/N)) * phase (n*(x - (k:ℝ)/N))) =
        phase (n*x) * (if m = n then (N:ℂ) else 0) := by
    rw [← phase_ortho hm (mem_range.mp hn), mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← phase_add, ← phase_add]
    congr 1
    ring
  simp only [kernel, ← mul_div_assoc (_ : ℂ), mul_sum, ← sum_div]
  rw [sum_comm, sum_congr rfl inner, sum_eq_single_of_mem m (mem_range.mpr hm)]
  · rw [ite_eq_left rfl, mul_div_cancel_right₀ _ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)]
  · intro n _ hn
    rw [ite_eq_right (Ne.symm hn), mul_zero]

/-- Exact Fourier interpolation; the word is little endian, but no Walsh
structure is required of the data. -/
theorem interpolate {n : ℕ} (f : Word n → ℝ) (x : ℝ) :
    trig f x = ∑ k ∈ range (2^n), trig f ((k:ℝ)/2^n) * kernel (2^n) (x - (k:ℝ)/2^n) := by
  have he (y : Word n) :
      phase (value y * x) = ∑ k ∈ range (2^n),
        phase (value y * ((k:ℝ)/2^n)) * kernel (2^n) (x - (k:ℝ)/2^n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using interpolate_phase (value_lt y) x
  unfold trig
  simp only [he, mul_sum, div_mul_eq_mul_div, sum_mul, mul_assoc, ← sum_div]
  rw [sum_comm]

private theorem interpolate_norm {n : ℕ} (f : Word n → ℝ) (x : ℝ) :
    ‖trig f x‖ ≤ ∑ k ∈ range (2^n),
      ‖trig f ((k:ℝ)/2^n)‖ * ‖kernel (2^n) (x - (k:ℝ)/2^n)‖ := by
  rw [interpolate f x]
  exact (norm_sum_le _ _).trans (by simp only [norm_mul]; exact le_rfl)

private theorem interpolate_norm_sq {b : ℕ} (hb : 1 ≤ b) (f : Word (2*b) → ℝ) (x : ℝ) :
    ‖trig f x‖^2 ≤ (16*b:ℝ) * ∑ k ∈ range (2^(2*b)),
      ‖trig f ((k:ℝ)/2^(2*b))‖^2 * ‖kernel (2^(2*b)) (x - (k:ℝ)/2^(2*b))‖ := by
  let a := fun k : ℕ => ‖trig f ((k:ℝ)/2^(2*b))‖
  let w := fun k : ℕ => ‖kernel (2^(2*b)) (x - (k:ℝ)/2^(2*b))‖
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (2^(2*b)))
    (r := fun k => a k * w k) (f := w) (g := fun k => a k ^ 2 * w k)
    (fun _ _ => norm_nonneg _) (fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun _ _ => by rw [mul_pow]; exact le_of_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) (interpolate_norm f x) 2).trans
    (cs.trans (mul_le_mul_of_nonneg_right (kernel_grid_sum hb x)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))))

private theorem sum_columns {b : ℕ} (hb : 1 ≤ b) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ∑ k ∈ range (2^(2*b)),
      a k * ‖kernel (2^(2*b)) ((j:ℝ)/p - (k:ℝ)/2^(2*b))‖) ≤
      16*(b:ℝ) * ∑ k ∈ range (2^(2*b)), a k := by
  rw [sum_sigma', sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [sum_sigma]
  simp_rw [← mul_sum]
  rw [mul_comm (16*(b:ℝ))]
  exact mul_le_mul_of_nonneg_left (kernel_sum hb _) (ha k)

end Grid
open Grid

/-- The separated rational grid interpolation estimate of §2. -/
theorem grid_interpolation {b : ℕ} (hb : 21 ≤ b) (f : Word (2*b) → ℝ) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖trig f ((j:ℝ)/p)‖) ≤
      16*(b:ℝ) * ∑ k ∈ range (2^(2*b)), ‖trig f ((k:ℝ)/2^(2*b))‖ := by
  refine le_trans ?_ (sum_columns (by omega : 1 ≤ b)
    (fun k => ‖trig f ((k:ℝ)/2^(2*b))‖) (fun _ => norm_nonneg _))
  exact sum_le_sum fun p _ => sum_le_sum fun j _ => interpolate_norm f ((j:ℝ)/p)

/-- The squared estimate uses Cauchy–Schwarz with the absolute kernel
as weight, then the same column bound as the first-moment estimate. -/
theorem grid_interpolation_sq {b : ℕ} (hb : 21 ≤ b) (f : Word (2*b) → ℝ) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖trig f ((j:ℝ)/p)‖^2) ≤
      (16*b:ℝ)^2 * ∑ k ∈ range (2^(2*b)), ‖trig f ((k:ℝ)/2^(2*b))‖^2 := by
  have hb' : 1 ≤ b := by omega
  refine (sum_le_sum (s := primes b) fun p _ =>
    sum_le_sum (s := Ico 1 p) fun j _ => interpolate_norm_sq hb' f ((j:ℝ)/p)).trans ?_
  simp_rw [← mul_sum]
  rw [sq (16*(b:ℝ)), mul_assoc (16*b:ℝ) (16*b:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_columns hb'
    (fun k => ‖trig f ((k:ℝ)/2^(2*b))‖^2) (fun _ => sq_nonneg _))
    (show 0 ≤ (16*b:ℝ) by positivity)

#print axioms grid_interpolation
#print axioms grid_interpolation_sq
end
end SharedSummaries
