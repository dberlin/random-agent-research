module

public import FormulaComposition.CountStructure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real
open scoped Classical
noncomputable section

variable {k u : ℕ} {a b : ℝ}

theorem eventually_cast (r : ℝ) : ∀ᶠ u : ℕ in atTop, r ≤ (u : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact (eventually_ge_atTop n).mono fun _ h => hn.trans (Nat.cast_le.mpr h)

theorem eventually_log (r : ℝ) : ∀ᶠ u : ℕ in atTop, r ≤ log (u : ℝ) := by
  filter_upwards [eventually_cast (exp r)] with u hu
  exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos r) hu)).mpr hu

/-- Only fixed powers are needed for the two slicing levels. -/
theorem poly_exp (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℕ in atTop, C * (u : ℝ) ^ n ≤ exp (a * u) := by
  let t := a / (n + 1 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [eventually_cast (C / t ^ (n+1))] with u hu
  have h := (div_le_iff₀ (by positivity : 0 < t ^ (n+1))).mp hu
  have h' : t * u ≤ exp (t * u) := by linarith [add_one_le_exp (t * u)]
  calc
    _ ≤ (u * t ^ (n+1)) * (u : ℝ) ^ n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (t * u) ^ (n+1) := by rw [mul_pow, pow_succ (u : ℝ)]; ring
    _ ≤ exp (t * u) ^ (n+1) := pow_le_pow_left₀ (by positivity) h' _
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; unfold t; field_simp

theorem poly_pow (C : ℝ) (n : ℕ) : ∀ᶠ u : ℕ in atTop, C * (u : ℝ) ^ n ≤ (2 : ℝ) ^ u := by
  filter_upwards [poly_exp C n (log_pos (by norm_num : (1 : ℝ) < 2))] with u hu
  rwa [mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at hu

def noise (a : ℝ) (u : ℕ) := ((2 : ℝ) ^ u) ^ a / (2 : ℝ) ^ u

def grow (u : ℕ) (x : ℝ) := 2 * (u : ℝ) ^ 4 * x

theorem grow_grow (u : ℕ) (x : ℝ) : grow u (grow u x) = 4 * (u : ℝ) ^ 8 * x := by
  unfold grow; ring

theorem noise_ge (ha : 0 ≤ a) (u : ℕ) : 1 / (2 : ℝ) ^ u ≤ noise a u :=
  div_le_div_of_nonneg_right (one_le_rpow (one_le_pow₀ (by norm_num)) ha) (by positivity)

theorem noise_dominate (h : a < b) (C : ℝ) (n : ℕ) :
    ∀ᶠ u : ℕ in atTop, C * (u : ℝ) ^ n * noise a u ≤ noise b u := by
  have hp : 0 < log 2 * (b - a) := mul_pos (log_pos (by norm_num)) (sub_pos.mpr h)
  filter_upwards [poly_exp C n hp] with u hu
  unfold noise
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← le_div_iff₀ (by positivity), ← rpow_sub (by positivity), rpow_def_of_pos (by positivity), log_pow]
  convert hu using 2; ring

private theorem margin_step (hu : (1 : ℝ) ≤ u) {x : ℝ} (hx : 1 / (2 : ℝ) ^ u ≤ x) :
    Margin u (u^2) x (grow u x) ∧ x ≤ grow u x := by
  have hp : 0 < u := Nat.cast_pos.mp (by linarith : 0 < (u : ℝ))
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hu' : 1 ≤ (u : ℝ) ^ 2 := one_le_pow₀ hu
  have h1 : x ≤ (u : ℝ) ^ 2 * x := le_mul_of_one_le_left hxp.le hu'
  have h2 : (u : ℝ) ^ 2 / 2 ^ u ≤ (u : ℝ) ^ 2 * x := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (u : ℝ))
  have hh : (u : ℝ) ^ 2 / 2 ^ u + x ≤ 2 * (u : ℝ) ^ 2 * x := by linarith
  unfold grow
  refine ⟨⟨by positivity, by positivity, ?_⟩, ?_⟩
  · push_cast; rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))
  · exact le_mul_of_one_le_left hxp.le (by linarith [one_le_pow₀ (n := 4) hu])

theorem scale_eventually (ha : 0 ≤ a) (hb : a < 1) : ∀ᶠ u : ℕ in atTop,
    Scale u (u^2) (noise a u) (grow u (noise a u)) (grow u (grow u (noise a u))) := by
  filter_upwards [eventually_cast 1, noise_dominate hb 16 12] with u hu ht
  have hn := noise_ge ha u
  obtain ⟨h1, hp⟩ := margin_step hu hn
  obtain ⟨h2, hq⟩ := margin_step hu (hn.trans hp)
  obtain ⟨h3, _⟩ := margin_step hu ((hn.trans hp).trans hq)
  have he : noise 1 u = 1 := by simp [noise, (show (2 : ℝ) ^ u ≠ 0 by positivity)]
  rw [he] at ht
  have hle : grow u (grow u (grow u (noise a u))) ≤ 1 / 2 := by unfold grow; linarith
  exact ⟨h1, h2, ⟨h3.1, by norm_num, h3.2.2.trans (div_le_div_of_nonneg_right hle (by positivity))⟩,
    (show (0 : ℝ) ≤ 1 / 2 ^ u by positivity).trans hn⟩

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.scale_eventually
