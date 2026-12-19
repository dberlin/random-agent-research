module
public import Transfer

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real

/-- Clip the shifted information to `[0,l]`. At zero probability the
information is infinite, so clipping gives `l`, not `-Real.log 0 + d`. -/
def clippedHeight (v d l : ℝ) : ℝ :=
  if v = 0 then l else min l (max 0 (-log v + d))

lemma clippedHeight_mem (v d : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ clippedHeight v d l ∧ clippedHeight v d l ≤ l := by
  unfold clippedHeight
  split
  · exact ⟨hl, le_rfl⟩
  · exact ⟨le_min hl (le_max_left ..), min_le_left ..⟩

/-- On the retained event for the lower barrier, take `d` negative. -/
lemma clippedHeight_load {v d l : ℝ} (hv : 0 ≤ v) (h : 0 < clippedHeight v d l) :
    exp (clippedHeight v d l) * v ≤ exp d := by
  rcases hv.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]; exact (exp_pos _).le
  have hm : clippedHeight v d l ≤ max 0 (-log v + d) := by
    rw [clippedHeight, ite_eq_right hp.ne']; exact min_le_right ..
  have hs := (lt_max_iff.mp (h.trans_le hm)).resolve_left (lt_irrefl _)
  rw [max_eq_right hs.le] at hm
  calc
    _ = exp (clippedHeight v d l + log v) := by rw [exp_add, exp_log hp]
    _ ≤ exp d := exp_le_exp.mpr (by linarith only [hm])

lemma clippedHeight_exp {v : ℝ} (hv : 0 ≤ v) (d l : ℝ) :
    exp (-clippedHeight v d l) ≤ exp (-d) * v + exp (-l) := by
  rcases hv.eq_or_lt with hz | hp
  · simp [← hz, clippedHeight]
  rw [clippedHeight, ite_eq_right hp.ne']
  rcases le_total l (max 0 (-log v + d)) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_left (mul_nonneg (exp_pos _).le hp.le)
  rw [min_eq_right h]
  calc
    _ ≤ exp (-d + log v) := exp_le_exp.mpr (by linarith only [le_max_right 0 (-log v + d)])
    _ = exp (-d) * v := by rw [exp_add, exp_log hp]
    _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le

private lemma log_ratio_tangent {q v a : ℝ} (hq : 0 ≤ q) (hqv : q ≤ v) (ha : 0 < a) :
    q * log (v / q) ≤ v / a - q + q * log a := by
  rcases hq.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, sub_zero, add_zero]
    exact div_nonneg (hq.trans hqv) ha.le
  have hr := div_pos (hp.trans_le hqv) hp
  have ht := log_le_sub_one_of_pos (div_pos hr ha)
  rw [log_div hr.ne' ha.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht hp.le
  rw [mul_sub, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne', mul_one] at hm
  linarith only [hm]

/-- The truncation term is paid before conditioning: even arbitrarily
small positive `q` contributes at most `exp (-l)` beyond the cap. -/
private lemma clip_error_pointwise {q v : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqv : q ≤ v)
    (d l : ℝ) : q * |-log q - clippedHeight v d l| ≤
      q * log (v / q) + q * |d| + exp (-l) := by
  rcases hq.eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, zero_add]; exact (exp_pos _).le
  have hv := hp.trans_le hqv
  have ht := log_le_sub_one_of_pos (div_pos (exp_pos (-l)) hp)
  rw [log_div (exp_pos _).ne' hp.ne', log_exp] at ht
  have hr := log_le_log hp hqv
  have he := (div_pos (exp_pos (-l)) hp).le
  have herr : |-log q - clippedHeight v d l| ≤ log (v / q) + |d| + exp (-l) / q := by
    rw [clippedHeight, ite_eq_right hv.ne', log_div hv.ne' hp.ne', abs_sub_le_iff]
    constructor
    · rw [sub_le_comm]
      exact le_min (by linarith only [ht, hr, abs_nonneg d])
        (le_trans (by linarith only [neg_le_abs d, he]) (le_max_right ..))
    · rw [sub_le_iff_le_add]
      exact (min_le_right ..).trans (max_le
        (by linarith only [hr, log_nonpos hp.le hq1, abs_nonneg d, he])
        (by linarith only [hr, le_abs_self d, he]))
  have hm := mul_le_mul_of_nonneg_left herr hp.le
  rwa [mul_add, mul_div_cancel₀ _ hp.ne', mul_add] at hm

variable {M : Type*} [Fintype M] {ν q v : M → ℝ}

/-- The finite Jensen estimate under the mask law tilted by `q`. No
positivity is required on individual masks, including those with `q = v = 0`. -/
theorem tilted_log_ratio_le (hν : ∀ m, 0 ≤ ν m) (hq : ∀ m, 0 ≤ q m)
    (hqv : ∀ m, q m ≤ v m) (hp : 0 < survivalMass ν q) :
    (∑ m, tiltedMask ν q m * log (v m / q m)) ≤ log (survivalMass ν v / survivalMass ν q) := by
  have hv : 0 < survivalMass ν v := hp.trans_le
    (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hqv m) (hν m))
  let a := survivalMass ν v / survivalMass ν q
  have ha : 0 < a := div_pos hv hp
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ m, ν m * (v m / a - q m + q m * log a) := by
      refine sum_le_sum fun m _ => ?_
      rw [← mul_assoc, tiltedMask, mul_div_cancel₀ _ hp.ne', mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_ratio_tangent (hq m) (hqv m) ha) (hν m)
    _ = _ := by
      have he : survivalMass ν v * a⁻¹ = survivalMass ν q := by unfold a; field_simp
      simp only [div_eq_mul_inv, mul_add, mul_sub, ← mul_assoc, sum_add_distrib,
        sum_sub_distrib, ← sum_mul]
      change survivalMass ν v * a⁻¹ - survivalMass ν q + survivalMass ν q * log a = _
      rw [he, sub_self, zero_add]; rfl

/-- Conditional mean absolute error for any signed shift, hence in particular
for both choices of barrier. `survivalMass ν q` is the probability of `C`. -/
theorem clippedHeight_mean_abs (hν : ∀ m, 0 ≤ ν m) (hn : ∑ m, ν m = 1)
    (hq : ∀ m, 0 ≤ q m) (hq1 : ∀ m, q m ≤ 1) (hqv : ∀ m, q m ≤ v m)
    (hp : 0 < survivalMass ν q) (d l : ℝ) :
    (∑ m, tiltedMask ν q m * |-log (q m) - clippedHeight (v m) d l|) ≤
      log (survivalMass ν v / survivalMass ν q) + |d| + exp (-l) / survivalMass ν q := by
  calc
    _ ≤ ∑ m, (tiltedMask ν q m * log (v m / q m) + tiltedMask ν q m * |d| +
        ν m * (exp (-l) / survivalMass ν q)) := by
      refine sum_le_sum fun m _ => ?_
      simp only [tiltedMask, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div, mul_assoc,
        ← mul_add (ν m)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (clip_error_pointwise (hq m) (hq1 m) (hqv m) d l) (hν m)) hp.le
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, tiltedMask_sum ν q hp,
        hn, one_mul, one_mul]
      exact add_le_add (add_le_add (tilted_log_ratio_le hν hq hqv hp) le_rfl) le_rfl

/-- The upper barrier pays its exponential penalty under the original law. -/
theorem clippedHeight_exp_mean (hν : ∀ m, 0 ≤ ν m) (hn : ∑ m, ν m = 1)
    (hv : ∀ m, 0 ≤ v m) (d l : ℝ) :
    (∑ m, ν m * exp (-clippedHeight (v m) d l)) ≤ exp (-d) * survivalMass ν v + exp (-l) := by
  apply (sum_le_sum (s := univ) fun m _ =>
    mul_le_mul_of_nonneg_left (clippedHeight_exp (hv m) d l) (hν m)).trans_eq
  simp only [mul_add, mul_left_comm (ν _) (exp (-d)), sum_add_distrib, ← mul_sum,
    ← sum_mul, hn, one_mul, survivalMass]

/-- Both conditional expectation replacements and the upper exponential
penalty used in the transfer to overlap. The mask set may be any finite type. -/
theorem clippedHeight_transfer (hν : ∀ m, 0 ≤ ν m) (hn : ∑ m, ν m = 1)
    (hq : ∀ m, 0 ≤ q m) (hq1 : ∀ m, q m ≤ 1) (hqv : ∀ m, q m ≤ v m)
    (hp : 0 < survivalMass ν q) {d : ℝ} (hd : 0 ≤ d) (l : ℝ) :
    let E := fun f : M → ℝ => ∑ m, tiltedMask ν q m * f m
    let R := log (survivalMass ν v / survivalMass ν q) + d + exp (-l) / survivalMass ν q
    |E (fun m => -log (q m)) - E (fun m => clippedHeight (v m) d l)| ≤ R ∧
    |E (fun m => -log (q m)) - E (fun m => clippedHeight (v m) (-d) l)| ≤ R ∧
    (∑ m, ν m * exp (-clippedHeight (v m) d l)) ≤ exp (-d) * survivalMass ν v + exp (-l) := by
  have h (s : ℝ) (hs : |s| = d) :
      |(∑ m, tiltedMask ν q m * -log (q m)) - (∑ m, tiltedMask ν q m * clippedHeight (v m) s l)| ≤
        log (survivalMass ν v / survivalMass ν q) + d + exp (-l) / survivalMass ν q := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (m : M) : 0 ≤ tiltedMask ν q m := div_nonneg (mul_nonneg (hν m) (hq m)) hp.le
    simp only [← mul_sub, abs_mul, abs_of_nonneg (ht _)]
    simpa only [hs] using clippedHeight_mean_abs hν hn hq hq1 hqv hp s l
  exact ⟨h d (abs_of_nonneg hd), h (-d) (by rw [abs_neg, abs_of_nonneg hd]),
    clippedHeight_exp_mean hν hn (fun m => (hq m).trans (hqv m)) d l⟩

end
end CriticalOverlap
