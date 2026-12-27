module

public import Fourier

@[expose] public section

namespace ThresholdCounting
noncomputable section

/-- Round toward the origin in each coordinate. -/
def numerator (n : ℕ) (x : ℝ) : ℤ := if x < 0 then -⌊n * |x|⌋ else ⌊n * |x|⌋
def grid (n : ℕ) (x : ℝ) := (numerator n x : ℝ) / n

def rounded (n : ℕ) (z : ℂ) : ℂ := ⟨grid n z.re, grid n z.im⟩

lemma grid_control {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |grid n x| ≤ |x| ∧ |x - grid n x| ≤ 1 / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let k : ℝ := ⌊n * |x|⌋
  have hk : 0 ≤ k := by unfold k; exact_mod_cast Int.floor_nonneg.mpr (by positivity : 0 ≤ n * |x|)
  have hu : k ≤ n * |x| := Int.floor_le _
  have hl : n * |x| < k + 1 := Int.lt_floor_add_one _
  have a : k / n ≤ |x| := (div_le_iff₀ hp).mpr (by linarith)
  have b : |x| - k / n ≤ 1 / n := by rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']; linarith
  by_cases h : x < 0
  · have he : grid n x = -(k / n) := by simp [grid, numerator, h, k, neg_div]
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ k / n), abs_le]
    rw [abs_of_neg h] at a b ⊢
    exact ⟨a, by constructor <;> linarith [show (0 : ℝ) ≤ 1 / n by positivity]⟩
  · have he : grid n x = k / n := by simp [grid, numerator, h, k]
    rw [he, abs_of_nonneg (by positivity : 0 ≤ k / n), abs_le]
    rw [abs_of_nonneg (le_of_not_gt h)] at a b ⊢
    exact ⟨a, by constructor <;> linarith [show (0 : ℝ) ≤ 1 / n by positivity]⟩

lemma round_control {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖rounded n z‖ ≤ ‖z‖ ∧ ‖z - rounded n z‖ ≤ 2 / n := by
  obtain ⟨hr, er⟩ := grid_control hn z.re
  obtain ⟨hi, ei⟩ := grid_control hn z.im
  constructor
  · have a := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have b := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs, sq_abs] at a b
    rw [Complex.norm_def, Complex.norm_def, rounded, Complex.normSq_mk, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt; nlinarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, rounded]
    exact (add_le_add er ei).trans_eq (by ring)

lemma rounding_precision {δ : ℝ} (h : 0 < δ) (z : ℂ) :
    ‖rounded ⌈2 / δ⌉₊ z‖ ≤ ‖z‖ ∧ ‖z - rounded ⌈2 / δ⌉₊ z‖ ≤ δ := by
  have hp : 0 < ⌈2 / δ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨a,e⟩ := round_control hp z
  exact ⟨a, e.trans ((div_le_iff₀ (by positivity)).mpr (by
    linarith [(div_le_iff₀ h).mp (Nat.le_ceil (2 / δ))]))⟩

end
end ThresholdCounting
