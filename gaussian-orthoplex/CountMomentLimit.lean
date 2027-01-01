module

public import CountRadial
public import VolumeMomentLimit

@[expose] public section
open MeasureTheory Set Filter Topology

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- At zero the count correction contributes `d z / 3` to the logarithmic derivative. -/
theorem laplaceBenchmark_deriv [NeZero d]
    (hJ : HasDerivWithinAt (fun c : ℝ => J (z d m) (Real.sqrt (2 * c)))
      (-z d m / 3) (Ici 0) 0) :
    HasDerivWithinAt (laplaceBenchmark d m)
      (-(d * (1 - z d m) * volumeBenchmark d m / 3)) (Ioi 0) 0 := by
  let Q (c : ℝ) := ∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))
  have hQ : HasDerivAt Q (-(2 / 3)) 0 := by
    apply (compact_laplace_deriv (K := Icc (-1 : ℝ) 1) isCompact_Icc
      (g := fun x => x ^ 2) (by fun_prop)).congr_deriv
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have h0 : Q 0 = 2 := by
    simp only [Q, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hpow : HasDerivWithinAt (fun c => Q c ^ d) (-(d * (2 : ℝ) ^ d / 3)) (Ioi 0) 0 := by
    apply (hQ.fun_pow d).hasDerivWithinAt.congr_deriv
    rw [h0]
    have he : (2 : ℝ) ^ (d - 1) * 2 = 2 ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
    rw [← he]
    ring
  have hE := (hJ.Ioi_of_Ici.const_mul (-(d : ℝ))).exp
  apply (hpow.mul hE).congr_deriv
  simp only [h0, mul_zero, Real.sqrt_zero, volumeBenchmark]
  ring

/-- The unshifted Laplace mass at zero is volume, and its derivative is minus inertia.
This one-sided comparison preserves the exact coefficient of the correction. -/
theorem compact_shifted_bound {K : Set E} (hc : IsCompact K)
    (hd : HasDerivWithinAt (laplaceBenchmark d m)
      (-(d * (1 - z d m) * volumeBenchmark d m / 3)) (Ioi 0) 0)
    (h : ∀ c : ℝ, 0 < c → laplaceBenchmark d m c ≤
      ∫ x in K, Real.exp (c * -(‖x‖ ^ 2))) :
    volumeBenchmark d m ≤ volume.real K ∧
      (volume.real K = volumeBenchmark d m →
        (∫ x in K, ‖x‖ ^ 2) ≤ d * (1 - z d m) * volume.real K / 3) := by
  let Z (c : ℝ) := ∫ x in K, Real.exp (c * -(‖x‖ ^ 2))
  have hZ : HasDerivWithinAt Z (-(∫ x in K, ‖x‖ ^ 2)) (Ioi 0) 0 :=
    (compact_laplace_deriv hc (g := fun x => ‖x‖ ^ 2) (by fun_prop)).hasDerivWithinAt
  have h0 : Z 0 = volume.real K := by
    simp only [Z, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  have hle : ∀ᶠ c in 𝓝[>] (0 : ℝ), laplaceBenchmark d m c ≤ Z c :=
    eventually_mem_nhdsWithin.mono h
  constructor
  · rw [← h0, ← laplaceBenchmark_zero]
    exact le_of_tendsto_of_tendsto hd.continuousWithinAt hZ.continuousWithinAt hle
  intro heq
  have he : Z 0 = laplaceBenchmark d m 0 := by rw [h0, heq, laplaceBenchmark_zero]
  have hs : (0 : ℝ) ∉ Ioi 0 := lt_irrefl _
  have ha := (hasDerivWithinAt_iff_tendsto_slope' hs).mp hd
  have hb := (hasDerivWithinAt_iff_tendsto_slope' hs).mp hZ
  rw [heq]
  apply neg_le_neg_iff.mp
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hle, self_mem_nhdsWithin] with c hh hc'
  rw [slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub hh le_rfl) (sub_nonneg.mpr (le_of_lt hc'))

end GaussianOrthoplex.Count
