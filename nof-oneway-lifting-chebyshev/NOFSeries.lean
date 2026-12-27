module

public import NOFCore

@[expose] public section
noncomputable section
open Real Finset Filter Polynomial.Chebyshev
open scoped Topology
namespace NOF

def tail (n : ℕ) := 1 / (2 * (n : ℝ) + 1)
def coeff (n : ℕ) := (-1 : ℝ)^n * (tail n - tail (n+1))

def S : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => S n x + coeff n * (T ℝ (2 * ((n : ℤ)+1))).eval x

def P (n : ℕ) (x : ℝ) := 2 / π * S n x
def delta (n : ℕ) := 2 / π * tail n

theorem tail_pos (n : ℕ) : 0 < tail n := by unfold tail; positivity

theorem coeff_abs (n : ℕ) : |coeff n| = tail n - tail (n+1) := by
  have h : tail (n+1) ≤ tail n := by unfold tail; gcongr; omega
  simp [coeff, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]

theorem S_even (n : ℕ) (x : ℝ) : S n (-x) = S n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [S, ih, T_eval_neg]

theorem S_zero (n : ℕ) : S n 0 = tail n := by
  induction n with
  | zero => simp [S, tail]
  | succ n ih =>
    rw [S, ih, T_eval_two_mul_zero, ← Nat.cast_succ, Int.cast_negOnePow_natCast]
    unfold coeff
    have h : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ]; linear_combination -(tail n - tail (n+1)) * h

theorem S_one (n : ℕ) : S n 1 = (∑ i ∈ range n, (-1 : ℝ)^i / (2*i+1)) +
    ∑ i ∈ range (n+1), (-1 : ℝ)^i / (2*i+1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S, ih, T_eval_one, mul_one, sum_range_succ _ (n+1), pow_succ]
    simp only [sum_range_succ, coeff, tail]; ring

theorem S_cos_step (n : ℕ) (x : ℝ) : S (n+1) (cos x) =
    S n (cos x) + coeff n * cos ((2*(n : ℝ)+2) * x) := by
  rw [S, T_real_cos]; push_cast; ring_nf

def ratio (n : ℕ) (x : ℝ) := S n (cos x) / cos x

theorem ratio_deriv (n : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (ratio n) ((-1 : ℝ)^n * tail n * sin ((2*(n : ℝ)+1)*x) / cos x ^ 2) x := by
  induction n with
  | zero =>
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) / cos) _ x
    simpa [tail] using (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_cos x) hx
  | succ n ih =>
    let a := 2*(n : ℝ)+2
    have h : ratio (n+1) = fun t => ratio n t + coeff n * cos (a*t) / cos t := by
      funext t; rw [ratio, S_cos_step, add_div]; rfl
    rw [h]
    have hc := (((hasDerivAt_id' x).const_mul a).cos.const_mul (coeff n)).div (hasDerivAt_cos x) hx
    convert ih.add hc using 1
    have hn : 2 * (n : ℝ) + 1 = a - 1 := by unfold a; ring
    have hp : 2 * ((n + 1 : ℕ) : ℝ) + 1 = a + 1 := by unfold a; push_cast; ring
    simp only [coeff, tail, pow_succ, hn, hp, sub_mul, add_mul, one_mul, sin_sub, sin_add]
    have ha : 1 < a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : 0 < a - 1 := by linarith
    have hp' : 0 < a + 1 := by linarith
    field_simp
    ring

theorem ratio_limit {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hp : 0 < cos x) :
    Tendsto (fun n => ratio n x) atTop (𝓝 (π/2)) := by
  have anchor : Tendsto (fun n => ratio n 0) atTop (𝓝 (π/2)) := by
    have h := tendsto_sum_pi_div_four.add (tendsto_sum_pi_div_four.comp (tendsto_add_atTop_nat 1))
    simpa only [ratio, cos_zero, div_one, S_one, Function.comp_def,
      show π/4 + π/4 = π/2 by ring] using h
  have ht : Tendsto tail atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / (2*(n : ℝ)+1)) atTop (𝓝 0)
    simp only [one_div]
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hbound (n : ℕ) : ‖ratio n x - ratio n 0‖ ≤ tail n / cos x ^ 2 * x := by
    have cmp {y : ℝ} (hy : y ∈ Set.Icc 0 x) : cos x ≤ cos y :=
      cos_le_cos_of_nonneg_of_le_pi hy.1 hx' hy.2
    have hd := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := x) (f := ratio n) (C := tail n / cos x ^ 2)
      (f' := fun y => (-1 : ℝ)^n * tail n * sin ((2*(n : ℝ)+1)*y) / cos y ^ 2)
      (fun _ hy => (ratio_deriv n (hp.trans_le (cmp hy)).ne').hasDerivWithinAt)
    have hem := hd (by
      intro y hy
      have hc := cmp (Set.Ico_subset_Icc_self hy)
      simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (tail_pos n), abs_of_pos (hp.trans_le hc)]
      exact div_le_div₀ (tail_pos n).le (mul_le_of_le_one_right (tail_pos n).le (abs_sin_le_one _))
        (by positivity) (by gcongr)) x ⟨hx,le_rfl⟩
    simpa using hem
  have h0 : Tendsto (fun n => ratio n x - ratio n 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm hbound
    simpa using (ht.div_const (cos x ^ 2)).mul_const x
  simpa using h0.add anchor

theorem S_limit {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun n => S n x) atTop (𝓝 (π/2 * |x|)) := by
  have he : (fun n => S n x) = (fun n => S n |x|) := by
    funext n
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, S_even]
  rw [he]
  rcases (abs_nonneg x).eq_or_lt with h|h
  · rw [← h, mul_zero]
    simp only [S_zero,tail,one_div]
    apply Tendsto.inv_tendsto_atTop; apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hc := cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans h.le) hx
  have ht := (ratio_limit (arccos_nonneg |x|) (arccos_le_pi |x|) (hc.symm ▸ h : 0 < cos (arccos |x|))).mul_const |x|
  simpa [ratio, hc, h.ne'] using ht

theorem S_tail {x : ℝ} (hx : |x| ≤ 1) (n m : ℕ) (h : n ≤ m) :
    |S n x - S m x| ≤ tail n - tail m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hb : |(T ℝ (2 * ((m : ℤ)+1))).eval x| ≤ 1 := by
      have he := cos_arccos (neg_le_of_abs_le hx) (le_of_abs_le hx)
      rw [← he, T_real_cos]; exact abs_cos_le_one _
    rw [S, ← sub_sub, sub_eq_add_neg (S n x - S m x)]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_mul]
    have hm := mul_le_of_le_one_right (abs_nonneg (coeff m)) hb
    rw [coeff_abs] at hm ⊢
    linarith

theorem P_error (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : abs (P n x - |x|) ≤ delta n := by
  have h : abs (S n x - π/2 * |x|) ≤ tail n := by
    apply le_of_tendsto ((tendsto_const_nhds.sub (S_limit hx)).abs)
    exact (eventually_ge_atTop n).mono fun m hm =>
      (S_tail hx n m hm).trans (sub_le_self _ (tail_pos m).le)
  unfold P delta
  rw [show 2 / π * S n x - |x| = 2 / π * (S n x - π/2 * |x|) by field_simp,
    abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / π)]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end NOF
