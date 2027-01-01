module

public import CountEndpoint

@[expose] public section
open MeasureTheory Set Filter Topology

namespace GaussianOrthoplex.Count

variable {u t : ℝ}

private theorem integral_pos_on_ray {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ t : ℝ, 0 < t → 0 < f t) : 0 < ∫ t in Ioi (0 : ℝ), f t := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hf t ht).le
  apply (integral_pos_iff_support_of_nonneg_ae h hi).mpr
  have hm : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) := by
    rw [Measure.restrict_apply_self]
    exact isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
  exact hm.trans_le (measure_mono fun t ht => (hf t ht).ne')

theorem C_pos : 0 < C :=
  half_pos (integral_pos_on_ray w_div_integrable fun _ ht => div_pos (w_pos ht) ht)

theorem b_ne_zero (hu : -1 < u) (hu' : u ≠ 0) (ht : 0 < t) : b u t ≠ 0 := by
  intro hb
  have h := b_root hu ht
  rw [hb, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact mul_ne_zero hu' (w_pos ht).ne' h.symm

private theorem b_square_eq (hu : -1 < u) (ht : 0 < t) :
    b u t ^ 2 / t = u * (w t / t) - b u t / t := by
  rw [← mul_div_assoc, ← b_root hu ht, ← sub_div, add_sub_cancel_left]

theorem b_square_integrable (hu : -1 < u) : IntegrableOn (fun t => b u t ^ 2 / t) (Ioi 0) := by
  have h : IntegrableOn (fun t => u * (w t / t) - b u t / t) (Ioi 0) :=
    (w_div_integrable.integrable.const_mul u).sub (b_div_integrable hu)
  exact h.congr_fun (fun _ ht => (b_square_eq hu ht).symm) measurableSet_Ioi

theorem b_square_identity (hu : -1 < u) :
    (∫ t in Ioi (0 : ℝ), b u t ^ 2 / t) = 2 * u * C - J u 0 := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), u * (w t / t) - b u t / t :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => b_square_eq hu ht)
    _ = _ := by
      rw [integral_sub (w_div_integrable.integrable.const_mul u) (b_div_integrable hu),
        integral_const_mul, C, J]
      ring

theorem J_strict (hu : -1 < u) (hu' : u ≠ 0) : J u 0 < 2 * u * C := by
  rw [← sub_pos, ← b_square_identity hu]
  exact integral_pos_on_ray (b_square_integrable hu) fun _ ht =>
    div_pos (sq_pos_of_ne_zero (b_ne_zero hu hu' ht)) ht

theorem exponent_strict {d m : ℕ} [NeZero d] [NeZero m] (hm : m ≠ 2 * d) :
    (2 * d - (m : ℝ)) * C < -(d : ℝ) * J (z d m) 0 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have he : (2 * d - (m : ℝ)) * C = -(d : ℝ) * (2 * z d m * C) := by
    unfold z
    field_simp
    ring
  rw [he]
  exact mul_lt_mul_of_neg_left (J_strict z_gt_neg_one (z_ne_zero hm)) (neg_neg_of_pos hd)

theorem volumeBenchmark_strict {d m : ℕ} [NeZero d] [NeZero m] (hm : m ≠ 2 * d) :
    (2 : ℝ) ^ d * Real.exp ((2 * d - (m : ℝ)) * C) < volumeBenchmark d m :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (exponent_strict hm)) (pow_pos zero_lt_two d)

end GaussianOrthoplex.Count
