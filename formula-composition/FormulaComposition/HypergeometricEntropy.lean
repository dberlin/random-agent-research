module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real Set

private theorem twice_log {t : ℝ} (ht : 0 < t) : 2 * log t ≤ t := by
  have hh := log_le_sub_one_of_pos (by positivity : 0 < t / 2)
  rw [log_div ht.ne' (by norm_num)] at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private noncomputable def term (c x : ℝ) := (c - x) * binEntropy x
private noncomputable def slope (c x : ℝ) := -binEntropy x + (c - x) * (log (1 - x) - log x)
private noncomputable def curvature (c x : ℝ) := -2 * (log (1 - x) - log x) -
  (c - x) / (x * (1 - x))

private theorem term_deriv (c : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (term c) (slope c x) x := by
  have h := ((hasDerivAt_id' x).const_sub c).mul (hasDerivAt_binEntropy hx.1.ne' hx.2.ne)
  unfold term slope
  convert h using 1; ring

private theorem slope_deriv (c : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (slope c) (curvature c x) x := by
  have hp := hx.1.ne'
  have hq := (sub_pos.mpr hx.2).ne'
  have h := (hasDerivAt_binEntropy hp hx.2.ne).neg.add (((hasDerivAt_id' x).const_sub c).mul
    ((((hasDerivAt_id' x).const_sub 1).log hq).sub (hasDerivAt_log hp)))
  unfold slope curvature
  convert h using 1; simp only [Pi.sub_apply]; field_simp; ring

/-- The two denominator terms absorb the logarithms separately after
expanding the log ratios. This avoids any singular endpoint derivatives. -/
private theorem curvature_pair {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    curvature (x + y) x + curvature (x + y) y ≤ 0 := by
  have step {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
      2 * (log v - (log u + log (1 - u))) ≤ v / (u * (1 - u)) := by
    have hp := sub_pos.mpr hu.2
    have hh := twice_log (div_pos hv.1 (mul_pos hu.1 hp))
    rwa [log_div hv.1.ne' (mul_pos hu.1 hp).ne', log_mul hu.1.ne' hp.ne'] at hh
  unfold curvature
  rw [add_sub_cancel_left, add_sub_cancel_right]
  linarith [step hx hy, step hy hx, log_nonpos hx.1.le hx.2.le, log_nonpos hy.1.le hy.2.le]

private noncomputable def profile (c x : ℝ) := term c x + term c (c - x)

private theorem profile_concave (c : ℝ) :
    ConcaveOn ℝ (Icc (max 0 (c - 1)) (min 1 c)) (profile c) := by
  let I := Icc (max 0 (c - 1)) (min 1 c)
  have h (x : ℝ) (hx : x ∈ interior I) : x ∈ Ioo 0 1 ∧ c - x ∈ Ioo 0 1 := by
    rw [show I = _ from rfl, interior_Icc] at hx
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (max_lt_iff.mp hx.1) (lt_min_iff.mp hx.2)
    exact ⟨⟨h₁, h₃⟩, by constructor <;> linarith⟩
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => slope c x - slope c (c - x))
    (f'' := fun x => curvature c x + curvature c (c - x)) (convex_Icc _ _)
  · unfold profile term; fun_prop
  · intro x hx
    obtain ⟨h₁, h₂⟩ := h x hx
    have hh := (term_deriv c h₁).add ((term_deriv c h₂).comp x ((hasDerivAt_id' x).const_sub c))
    apply HasDerivAt.hasDerivWithinAt
    unfold profile
    convert hh using 1
    · rfl
    · ring
  · intro x hx
    obtain ⟨h₁, h₂⟩ := h x hx
    have hh := (slope_deriv c h₁).sub ((slope_deriv c h₂).comp x ((hasDerivAt_id' x).const_sub c))
    apply HasDerivAt.hasDerivWithinAt
    convert hh using 1
    · rfl
    · ring
  · intro x hx
    obtain ⟨h₁, h₂⟩ := h x hx
    simpa only [add_sub_cancel] using curvature_pair h₁ h₂

private theorem entropy_midpoint {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    y * binEntropy x + x * binEntropy y ≤ (x + y) * binEntropy ((x + y) / 2) := by
  have hmem : x ∈ Icc (max 0 (x + y - 1)) (min 1 (x + y)) ∧
      y ∈ Icc (max 0 (x + y - 1)) (min 1 (x + y)) := by
    simp only [mem_Icc, max_le_iff, le_min_iff] at *
    constructor <;> constructor <;> constructor <;> linarith
  have hh := (profile_concave (x + y)).2 hmem.1 hmem.2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ) / 2 * x + 1 / 2 * y = (x + y) / 2 by ring,
    profile, term, add_sub_cancel_left, add_sub_cancel_right,
    show x + y - (x + y) / 2 = (x + y) / 2 by ring] at hh
  linarith

/-- Lemma 4.2. Natural entropy is used on both sides; division by log 2
recovers the inequality in bits. Both extreme correlations are included. -/
theorem hypergeometric_entropy {p ρ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hl : -min (p / (1 - p)) ((1 - p) / p) ≤ ρ) (hu : ρ ≤ 1) :
    p * binEntropy ((1 - p) * (1 - ρ)) + (1 - p) * binEntropy (p * (1 - ρ)) ≤
      binEntropy ((1 - |ρ|) / 2) := by
  have hp0 := sub_pos.mpr hp'
  have hl' : -ρ ≤ min (p / (1 - p)) ((1 - p) / p) := by linarith
  have h₁ := (le_div_iff₀ hp0).mp ((le_min_iff.mp hl').1)
  have h₂ := (le_div_iff₀ hp).mp ((le_min_iff.mp hl').2)
  have hx : (1 - p) * (1 - ρ) ∈ Icc 0 1 :=
    ⟨mul_nonneg hp0.le (sub_nonneg.mpr hu), by linarith⟩
  have hy : p * (1 - ρ) ∈ Icc 0 1 := ⟨mul_nonneg hp.le (sub_nonneg.mpr hu), by linarith⟩
  rcases hu.eq_or_lt with rfl | hlt
  · norm_num
  have he : binEntropy ((1 - |ρ|) / 2) = binEntropy ((1 - ρ) / 2) := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show (1 - -ρ) / 2 = 1 - (1 - ρ) / 2 by ring, binEntropy_one_sub]
  have hh := entropy_midpoint hx hy
  rw [show (1 - p) * (1 - ρ) + p * (1 - ρ) = 1 - ρ by ring] at hh
  rw [he]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith

end FormulaComposition.Smooth
