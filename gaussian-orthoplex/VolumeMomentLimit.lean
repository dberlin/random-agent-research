module

public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology

namespace GaussianOrthoplex

section Laplace

variable {X : Type*} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]

/-- With parameter equal to half the squared dilation, the first derivative at zero
is minus the unnormalized moment. Compactness allows both signs of the parameter. -/
theorem compact_laplace_deriv {K : Set X} (hc : IsCompact K) {g : X → ℝ} (hg : Continuous g) :
    HasDerivAt (fun c : ℝ => ∫ x in K, Real.exp (c * -g x)) (-(∫ x in K, g x)) 0 := by
  let F (c : ℝ) (x : X) := Real.exp (c * -g x)
  let G (c : ℝ) (x : X) := F c x * -g x
  have hf (c : ℝ) : Continuous (F c) := by unfold F; fun_prop
  have hG : Continuous (fun p : ℝ × X => G p.1 p.2) := by unfold G F; fun_prop
  have hG0 : Continuous (G 0) := (hf 0).fun_mul hg.neg
  have hd (x : X) (c : ℝ) : HasDerivAt (fun u => F u x) (G c x) c := by
    unfold G F
    exact ((hasDerivAt_id' c).mul_const (-g x)).exp.congr_deriv (by ring)
  let s := Icc (-1 : ℝ) 1
  have hs : s ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) one_pos
  have hcompact : IsCompact (s ×ˢ K) := isCompact_Icc.prod hc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (f := fun p => G p.1 p.2) hG.continuousOn
  have hbound : ∀ᵐ x ∂volume.restrict K, ∀ c ∈ s, ‖G c x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact fun c hcs => hC (c, x) ⟨hcs, hx⟩
  have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) (μ := volume.restrict K) hs
    (Eventually.of_forall fun c => (hf c).aestronglyMeasurable)
    ((hf 0).continuousOn.integrableOn_compact hc) hG0.aestronglyMeasurable hbound
    (integrableOn_const hc.measure_lt_top.ne) (Eventually.of_forall fun x c _ => hd x c)
  exact hm.2.congr_deriv (by simp only [G, F, zero_mul, Real.exp_zero, one_mul, integral_neg])

end Laplace

private theorem interval_laplace_deriv (d : ℕ) :
    HasDerivAt (fun c : ℝ => (∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))) ^ d)
      (-(d * (2 : ℝ) ^ d / 3)) 0 := by
  have hi : (∫ x in Icc (-1 : ℝ) 1, x ^ 2) = 2 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hd := compact_laplace_deriv (K := Icc (-1 : ℝ) 1) isCompact_Icc
    (g := fun x => x ^ 2) (by fun_prop)
  apply (hd.fun_pow d).congr_deriv
  have hv : (∫ x in Icc (-1 : ℝ) 1, Real.exp (0 * -(x ^ 2))) = 2 := by
    simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  rw [hv, hi]
  cases d with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

/-- Comparison at every positive inverse scale, with equal masses at zero,
compares the first derivatives there in the opposite order on moments. -/
theorem moment_upper_of_laplace {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : IsCompact K) (heq : volume.real K = (2 : ℝ) ^ d)
    (h : ∀ c : ℝ, 0 < c → (∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))) ^ d ≤
      ∫ x in K, Real.exp (c * -(‖x‖ ^ 2))) :
    (∫ x in K, ‖x‖ ^ 2) ≤ d * volume.real K / 3 := by
  let Z (c : ℝ) := ∫ x in K, Real.exp (c * -(‖x‖ ^ 2))
  let Q (c : ℝ) := (∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))) ^ d
  have he : Z 0 = Q 0 := by
    simp only [Z, Q, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, heq,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hd : HasDerivAt (fun c => Z c - Q c)
      (-(∫ x in K, ‖x‖ ^ 2) - -(d * (2 : ℝ) ^ d / 3)) 0 :=
    (compact_laplace_deriv hc (g := fun x => ‖x‖ ^ 2) (by fun_prop)).fun_sub
      (interval_laplace_deriv d)
  have hnn : 0 ≤ -(∫ x in K, ‖x‖ ^ 2) - -(d * (2 : ℝ) ^ d / 3) := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2 ?_
    filter_upwards [self_mem_nhdsWithin] with c hc'
    simp only [slope_def_field, he, sub_self, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (h c hc')) (le_of_lt hc')
  rw [heq]
  exact neg_le_neg_iff.mp (sub_nonneg.mp hnn)

end GaussianOrthoplex
