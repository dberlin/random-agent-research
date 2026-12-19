module
public import Transfer
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Filter Topology Real

private def rootLength (n : ℕ) : ℝ := √(n + 1 : ℝ)

private lemma root_pos (n : ℕ) : 0 < rootLength n := by unfold rootLength; positivity

private lemma inverse_sum (n : ℕ) :
    ∑ j ∈ range (n+1), (rootLength j)⁻¹ ≤ 2 * rootLength n := by
  have step (j : ℕ) : (rootLength j)⁻¹ ≤ 2 * (√(↑(j+1) : ℝ) - √j) := by
    have hj := root_pos j
    have hle : √(j:ℝ) ≤ rootLength j := sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
    have hd : (rootLength j + √(j:ℝ)) * (rootLength j - √(j:ℝ)) = 1 := by
      rw [← sq_sub_sq, rootLength, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      ring
    rw [Nat.cast_succ]
    change (rootLength j)⁻¹ ≤ 2 * (rootLength j - √(j:ℝ))
    rw [inv_le_iff_one_le_mul₀ hj]
    linarith only [hd, mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hle)]
  refine (sum_le_sum (s := range (n+1)) fun j _ => step j).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun j : ℕ => √(j:ℝ)), Nat.cast_zero, sqrt_zero, sub_zero,
    Nat.cast_succ, rootLength]

/-- The discrete increment of the logarithm is at most twice the relative
increment of the square root, so the weighted sum telescopes. -/
private lemma log_step (n : ℕ) :
    (logLength (n+1) - logLength n) * rootLength n ≤
      2 * (rootLength (n+1) - rootLength n) := by
  have h := log_le_sub_one_of_pos (div_pos (root_pos (n+1)) (root_pos n))
  rw [log_div (root_pos (n+1)).ne' (root_pos n).ne', sub_le_iff_le_add] at h
  have he (j : ℕ) : log (rootLength j) = logLength j / 2 :=
    log_sqrt (by positivity : 0 ≤ (j:ℝ) + 1)
  rw [he, he] at h
  have ht := mul_le_mul_of_nonneg_right h (root_pos n).le
  rw [add_mul, sub_mul, div_mul_cancel₀ _ (root_pos n).ne'] at ht
  linarith only [ht]

private lemma weighted_sum (n : ℕ) :
    ∑ j ∈ range (n+1), (logLength n - logLength j) * (rootLength j)⁻¹ ≤
      4 * rootLength n := by
  induction n with
  | zero => simp [rootLength]
  | succ n ih =>
    rw [sum_range_succ, sub_self, zero_mul, add_zero]
    calc
      _ = (∑ j ∈ range (n+1), (logLength n - logLength j) * (rootLength j)⁻¹) +
          (logLength (n+1) - logLength n) * (∑ j ∈ range (n+1), (rootLength j)⁻¹) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        have hd := sub_nonneg.mpr (logLength_mono (Nat.le_succ n))
        linarith only [ih, log_step n, mul_le_mul_of_nonneg_left (inverse_sum n) hd]

private lemma gap_term {n i j : ℕ} (he : i + j = n) {a C : ℝ} (ha : 0 ≤ a)
    (hc : 0 < C) (hu : a * rootLength i * rootLength j ≤ C) :
    a * (logLength n - logLength j) ≤ a +
      (2 * C / rootLength n) * ((logLength n - logLength j) * (rootLength j)⁻¹) := by
  have hd : 0 ≤ logLength n - logLength j :=
    sub_nonneg.mpr (logLength_mono (he ▸ Nat.le_add_left j i))
  rcases le_total i j with hij | hij
  · have hratio : ((n:ℝ) + 1) / (j + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity), ← he, Nat.cast_add]
      linarith [(Nat.cast_le.mpr hij : (i:ℝ) ≤ j)]
    have hlog : logLength n - logLength j ≤ 1 := by
      unfold logLength
      rw [← log_div (by positivity) (by positivity)]
      linarith only [hratio, log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/(j+1))]
    exact (mul_le_of_le_one_right ha hlog).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (by positivity) (root_pos n).le)
        (mul_nonneg hd (inv_nonneg.mpr (root_pos j).le))))
  · have hr : rootLength n ≤ 2 * rootLength i := by
      rw [rootLength, rootLength, sqrt_le_left (by positivity), mul_pow,
        sq_sqrt (by positivity), ← he, Nat.cast_add]
      linarith [(Nat.cast_le.mpr hij : (j:ℝ) ≤ i)]
    have hw : a ≤ 2 * C / rootLength n * (rootLength j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (root_pos j), le_div_iff₀ (root_pos n)]
      linarith only [hu, mul_le_mul_of_nonneg_left hr (mul_nonneg ha (root_pos j).le)]
    apply le_add_of_nonneg_of_le ha
    exact (mul_le_mul_of_nonneg_right hw hd).trans_eq (by ring)

/-- The arcsine envelope costs only a constant in mean logarithmic length,
uniformly up to and including the two endpoints. -/
theorem arcsine_gap_bound (p : ∀ n : ℕ, Time n → ℝ) (hp : ∀ n i, 0 ≤ p n i)
    (hs : ∀ n, ∑ i, p n i = 1) (C : ℝ) (hc : 0 < C)
    (hu : ∀ n i, p n i * Real.sqrt (i.val+1:ℝ) * Real.sqrt ((n-i.val:ℕ)+1:ℝ) ≤ C)
    (n : ℕ) : logGap p n ≤ 1 + 8 * C := by
  let f := fun j => (logLength n - logLength j) * (rootLength j)⁻¹
  have hf : (∑ i : Time n, f (n - i.val)) ≤ 4 * rootLength n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (n - i)) (n+1)]
    exact (sum_range_reflect f (n+1)).le.trans (weighted_sum n)
  calc
    _ ≤ ∑ i : Time n, (p n i + 2*C / rootLength n * f (n - i.val)) := by
      exact sum_le_sum fun i _ => gap_term (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (hp n i) hc (hu n i)
    _ ≤ _ := by
      rw [sum_add_distrib, hs, ← mul_sum]
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left hf (div_nonneg (by positivity) (root_pos n).le)).trans_eq ?_
      have hn := (root_pos n).ne'
      field_simp
      ring

theorem arcsine_gap (p : ∀ n : ℕ, Time n → ℝ) (hp : ∀ n i, 0 ≤ p n i)
    (hs : ∀ n, ∑ i, p n i = 1) (C : ℝ) (hc : 0 < C)
    (hu : ∀ n i, p n i * Real.sqrt (i.val+1:ℝ) * Real.sqrt ((n-i.val:ℕ)+1:ℝ) ≤ C) :
    Tendsto (fun n => logGap p n / logLength n) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (logLength_tendsto.const_div_atTop (1 + 8*C))
    (fun n => div_nonneg (logGap_nonneg p hp n) (logLength_nonneg n))
    (fun n => div_le_div_of_nonneg_right (arcsine_gap_bound p hp hs C hc hu n)
      (logLength_nonneg n))

end
end CriticalOverlap
