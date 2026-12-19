module
public import Source

@[expose] public section

namespace CriticalMemory
noncomputable section

variable (p : Source)

lemma gain_nonneg (h c : ℝ) (xs : Word) : 0 ≤ gain p h c xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (le_max_left _ _) (ih _)

private lemma sum_le_gain_aux (h c : ℝ) (xs : Word) :
    (xs.map (z p)).sum ≤ max 0 c + gain p h c xs := by
  induction xs generalizing c with
  | nil => simp [gain]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, gain]
    have hclip : max 0 (clip h (c - z p x)) ≤ max 0 (c - z p x) :=
      max_le (le_max_left _ _) (min_le_right _ _)
    have hstep : z p x + max 0 (c - z p x) ≤ max 0 c + max 0 (z p x - c) := by
      rcases le_total c (z p x) with hx | hx
      · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_right (sub_nonneg.mpr hx)]
        linarith [le_max_right (0 : ℝ) c]
      · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hx)]
        linarith [le_max_right (0 : ℝ) c]
    linarith only [ih (clip h (c - z p x)), hclip, hstep]

lemma sum_le_gain (h : ℝ) (xs : Word) : (xs.map (z p)).sum ≤ gain p h 0 xs := by
  simpa using sum_le_gain_aux p h 0 xs

private lemma gain_mono_aux (xs : Word) {h H c d : ℝ} (hh : h ≤ H) (hc : c ≤ d) :
    gain p H d xs ≤ gain p h c xs := by
  induction xs generalizing c d with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [gain, gain]
    exact add_le_add (max_le_max le_rfl (sub_le_sub_left hc _))
      (ih (min_le_min hh (max_le_max le_rfl (sub_le_sub_right hc _))))

lemma gain_antitone (c : ℝ) (xs : Word) : Antitone (fun h => gain p h c xs) :=
  fun _ _ hh => gain_mono_aux p xs hh le_rfl

namespace Buffer

/-- Final buffer level, starting at `c`. -/
def level (h : ℝ) : ℝ → Word → ℝ
  | c, [] => c
  | c, x :: xs => level h (clip h (c - z p x)) xs

/-- Total upper overshoot; `gain` is the total lower overshoot. -/
def overflow (h : ℝ) : ℝ → Word → ℝ
  | _, [] => 0
  | c, x :: xs => max 0 (c - z p x - h) + overflow h (clip h (c - z p x)) xs

/-- Sum of squared overshoots at both boundaries. -/
def squares (h : ℝ) : ℝ → Word → ℝ
  | _, [] => 0
  | c, x :: xs => (max 0 (z p x - c) ^ 2 + max 0 (c - z p x - h) ^ 2) +
      squares h (clip h (c - z p x)) xs

def potential (h c : ℝ) : ℝ := 2 * h * c - c ^ 2

private lemma clip_mem {h : ℝ} (hh : 0 ≤ h) (v : ℝ) : clip h v ∈ Set.Icc 0 h :=
  ⟨le_min hh (le_max_left _ _), min_le_left _ _⟩

lemma level_mem {h c : ℝ} (hc : c ∈ Set.Icc 0 h) (xs : Word) :
    level p h c xs ∈ Set.Icc 0 h := by
  induction xs generalizing c with
  | nil => exact hc
  | cons x xs ih => exact ih (clip_mem (hc.1.trans hc.2) _)

private lemma step {h : ℝ} (hh : 0 ≤ h) (c y : ℝ) :
    clip h (c - y) + max 0 (c - y - h) = c - y + max 0 (y - c) ∧
    potential h (clip h (c - y)) = potential h c + (2*c - 2*h)*y - y^2 +
      2*h * max 0 (y - c) + (max 0 (y - c)^2 + max 0 (c - y - h)^2) := by
  unfold clip potential
  rcases le_total c y with hcy | hcy
  · rw [max_eq_left (sub_nonpos.mpr hcy), min_eq_right hh,
        max_eq_left (show c - y - h ≤ 0 by linarith), max_eq_right (sub_nonneg.mpr hcy)]
    constructor <;> ring
  rw [max_eq_right (sub_nonneg.mpr hcy), max_eq_left (sub_nonpos.mpr hcy)]
  rcases le_total (c - y) h with hv | hv
  · rw [min_eq_right hv, max_eq_left (sub_nonpos.mpr hv)]
    constructor <;> ring
  · rw [min_eq_left hv, max_eq_right (sub_nonneg.mpr hv)]
    constructor <;> ring

lemma level_balance (hc : mean p (z p) = 0) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    expect p n (level p h c) + expect p n (overflow p h c) = c + expect p n (gain p h c) := by
  induction n generalizing c with
  | zero => simp [expect, level, overflow, gain]
  | succ n ih =>
    have one (x : Letter) :
        expect p n (level p h (clip h (c - z p x))) +
          (max 0 (c - z p x - h) + expect p n (overflow p h (clip h (c - z p x)))) =
        c + (-1) * z p x +
          (max 0 (z p x - c) + expect p n (gain p h (clip h (c - z p x)))) := by
      linarith only [ih (clip h (c - z p x)), (step hh c (z p x)).1]
    have avg := congrArg (mean p) (funext one)
    simp only [expect, level, overflow, gain, expect_add, expect_const, mean_add,
      mean_mul, mean_const, hc, mul_zero, add_zero] at avg ⊢
    exact avg

/-- Exact finite-horizon quadratic balance before estimating the boundary losses. -/
lemma gain_balance (hc : mean p (z p) = 0) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    2*h * expect p n (gain p h c) + expect p n (squares p h c) + potential h c =
      n * variance p + expect p n (fun xs => potential h (level p h c xs)) := by
  induction n generalizing c with
  | zero => simp [expect, gain, squares, level]
  | succ n ih =>
    have one (x : Letter) :
        2*h * (max 0 (z p x - c) + expect p n (gain p h (clip h (c - z p x)))) +
          ((max 0 (z p x - c)^2 + max 0 (c - z p x - h)^2) +
            expect p n (squares p h (clip h (c - z p x)))) + potential h c +
          (2*c - 2*h) * z p x =
        n * variance p + z p x ^ 2 +
          expect p n (fun xs => potential h (level p h (clip h (c - z p x)) xs)) := by
      linarith only [ih (clip h (c - z p x)), (step hh c (z p x)).2]
    have avg := congrArg (mean p) (funext one)
    simp only [expect, gain, squares, level, expect_add, expect_const, mean_add,
      mean_mul, mean_const, hc, mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul] at avg ⊢
    exact avg

lemma squares_nonneg (h c : ℝ) (xs : Word) : 0 ≤ squares p h c xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (ih _)

lemma squares_le {h K c : ℝ} (hK : ∀ x, |z p x| ≤ K) (hc : c ∈ Set.Icc 0 h) (xs : Word) :
    squares p h c xs ≤ K * (gain p h c xs + overflow p h c xs) := by
  induction xs generalizing c with
  | nil => simp [squares, gain, overflow]
  | cons x xs ih =>
    have hk := (abs_nonneg _).trans (hK x)
    have hlo : max 0 (z p x - c) ≤ K :=
      max_le hk ((sub_le_self _ hc.1).trans (abs_le.mp (hK x)).2)
    have hhi : max 0 (c - z p x - h) ≤ K :=
      max_le hk (by linarith only [hc.2, (abs_le.mp (hK x)).1])
    rw [squares, gain, overflow]
    linarith only [ih (clip_mem (hc.1.trans hc.2) (c - z p x)),
      mul_le_mul_of_nonneg_right hlo (le_max_left 0 (z p x - c)),
      mul_le_mul_of_nonneg_right hhi (le_max_left 0 (c - z p x - h))]

end Buffer

open Buffer

lemma expect_gain_le (hc : mean p (z p) = 0) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    expect p n (gain p h 0) ≤ n * variance p / (2*h) + h/2 := by
  have hloss := expect_mono p n (squares_nonneg p h 0)
  have hpot : expect p n (fun xs => potential h (level p h 0 xs)) ≤ expect p n (fun _ => h^2) := by
    apply expect_mono
    intro xs
    unfold potential
    linarith only [sq_nonneg (h - level p h 0 xs)]
  have hb := gain_balance p hc n hh.le 0
  rw [expect_const] at hloss hpot
  rw [show potential h 0 = 0 by simp [potential]] at hb
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 2*h)]
  linarith only [hb, hloss, hpot]

lemma le_expect_gain (hc : mean p (z p) = 0) (n : ℕ) {h K : ℝ} (hh : 0 < h)
    (hK : ∀ x, |z p x| ≤ K) :
    n * variance p / (2*(h+K)) ≤ expect p n (gain p h 0) := by
  have hk := (abs_nonneg _).trans (hK (false, false))
  have hstart : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hlevel := expect_mono p n (f := fun _ => 0) (g := level p h 0)
    (fun xs => (level_mem p hstart xs).1)
  rw [expect_const] at hlevel
  have htop : expect p n (overflow p h 0) ≤ expect p n (gain p h 0) := by
    linarith only [hlevel, level_balance p hc n hh.le 0]
  have hpot := expect_mono p n (f := fun _ => 0) (g := fun xs => potential h (level p h 0 xs))
    (fun xs => by
      obtain ⟨hl, hu⟩ := level_mem p hstart xs
      unfold potential
      linarith only [mul_nonneg (show 0 ≤ 2*h - level p h 0 xs by linarith) hl])
  rw [expect_const] at hpot
  have hloss := expect_mono p n (squares_le p hK hstart)
  rw [expect_mul, expect_add] at hloss
  have hb := gain_balance p hc n hh.le 0
  rw [show potential h 0 = 0 by simp [potential]] at hb
  rw [div_le_iff₀ (by positivity : 0 < 2*(h+K))]
  linarith only [hb, hloss, hpot, mul_le_mul_of_nonneg_left htop hk]

end
end CriticalMemory
