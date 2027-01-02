module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Quadratic weights in the signed-frame radial integral. The minimum must be
    taken on a left half-line, not on the segment joining zero and the argument. -/

@[expose] public section

namespace SphericalCovering.Radial

noncomputable def weight (a b x : ℝ) := 1 - a * x + b * x ^ 2
noncomputable def lower (a b δ : ℝ) := weight a b (min δ (a / (2*b)))

variable {a b δ x : ℝ}

private theorem b_pos (ha : 0 < a) (hb : 4 * a ^ 2 ≤ 3 * b) : 0 < b := by
  nlinarith [sq_pos_of_pos ha]

theorem weight_positive (hb : 4 * a ^ 2 ≤ 3 * b) (y : ℝ) :
    0 < weight a b y := by
  unfold weight
  nlinarith only [sq_nonneg (a * y - 1), sq_nonneg (a * y),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

theorem lower_le_weight (hb : 0 < b) (hx : x ≤ δ) : lower a b δ ≤ weight a b x := by
  let t := a / (2*b)
  have ht : 2 * b * t = a := mul_div_cancel₀ _ (by positivity)
  have hs : 0 ≤ (x - t)^2 - (min δ t - t)^2 := by
    rcases le_total δ t with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self]
      simpa using sq_nonneg (x - t)
  change weight a b (min δ t) ≤ _
  unfold weight
  linarith only [mul_nonneg hb.le hs, congrArg (fun z => z * (x - min δ t)) ht]

/-- Use the fourth-order Taylor majorant at the vertex if it lies before δ.
For negative δ this uses the majorant at δ itself, never its value at zero. -/
theorem price_envelope (ha : 0 < a) (hb : 0 < b) (D : ℝ → ℝ) {J : ℝ}
    (hD : AntitoneOn D (Set.uIcc 0 δ))
    (ht : ∀ u ∈ Set.uIcc 0 δ, D u ≤ J * weight a b u) :
    δ ^ 2 * D δ ≤ δ ^ 2 * (J * lower a b δ) := by
  have hm : min δ (a / (2*b)) ∈ Set.uIcc 0 δ := by
    have hp : 0 ≤ a / (2*b) := by positivity
    exact ⟨le_min (min_le_right _ _) ((min_le_left _ _).trans hp),
      (min_le_left _ _).trans (le_max_right _ _)⟩
  exact mul_le_mul_of_nonneg_left
    ((hD hm Set.right_mem_uIcc (min_le_left _ _)).trans (ht _ hm)) (sq_nonneg _)

theorem radial_argument {w V S : ℝ} (hw : 0 < w + V) :
    (V-S) * ((w+S)/(w+V)) ≤ V-S := by
  rw [← mul_div_assoc, div_le_iff₀ hw]
  linarith only [sq_nonneg (V-S)]

/-- Gram determinant of the two vectors representing the weights. -/
theorem pair_inner (hb : 4 * a ^ 2 ≤ 3 * b) (u v : ℝ) :
    1 - a * (u+v)/2 + b*u*v ≤ Real.sqrt (weight a b u * weight a b v) := by
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ 4*b - a^2 := by nlinarith only [hb, sq_nonneg a]
  unfold weight
  linarith only [mul_nonneg h (sq_nonneg (u-v))]

/-- The paired integrand bound. The sign change at `y² = 1/3` is essential. -/
theorem paired_weight (ha : 0 < a) (hb : 4 * a ^ 2 ≤ 3 * b) (hx : x ≤ δ) (y : ℝ) :
    lower a b δ * (1 - 3*y^2) ≤
      Real.sqrt (weight a b (x*(1+y)^2) * weight a b (x*(1-y)^2)) := by
  have hb' := b_pos ha hb
  rcases le_total (1 - 3*y^2) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (weight_positive hb _).le h).trans
      (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_right (lower_le_weight hb' hx) h).trans
  apply le_trans _ (pair_inner hb _ _)
  have hp : 0 ≤ 3 - 4*a*x + b*x^2 := by
    linarith only [sq_nonneg (3-2*a*x), mul_le_mul_of_nonneg_right hb (sq_nonneg x)]
  unfold weight
  linarith only [mul_nonneg (sq_nonneg y) hp,
    mul_nonneg (mul_nonneg hb'.le (sq_nonneg x)) (sq_nonneg (y^2))]

/-- The unpaired part uses a scale of at most one and a positive displacement. -/
theorem unpaired_weight (hb : 0 < b) (hd : 0 ≤ δ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    lower a b δ ≤ weight a b (δ * r^2) := by
  apply lower_le_weight hb
  exact mul_le_of_le_one_right hd (by nlinarith [hr.1, hr.2])

end SphericalCovering.Radial
