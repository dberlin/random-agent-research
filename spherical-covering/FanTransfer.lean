module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Real Finset

namespace SphericalCovering

/-- The interior dihedral angle of a regular chamber, written using its common
    off-diagonal Gram entry. -/
noncomputable def regularAngle (n : ℕ) (a : ℝ) : ℝ :=
  Real.arccos (a / (1 + ((n : ℝ) - 2) * a))

theorem regular_angle_bounds {n : ℕ} {a : ℝ} (hn : 7 ≤ n) (ha : 0 < a) :
    2 * π / 5 < regularAngle n a ∧ regularAngle n a < π / 2 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 5 * a < 1 + ((n : ℝ) - 2) * a := by nlinarith
  have hd : 0 < 1 + ((n : ℝ) - 2) * a := by linarith
  have hq : 0 < a / (1 + ((n : ℝ) - 2) * a) := div_pos ha hd
  have hu : a / (1 + ((n : ℝ) - 2) * a) < 1 / 5 := (div_lt_iff₀ hd).mpr (by linarith)
  refine ⟨?_, Real.arccos_lt_pi_div_two.mpr hq⟩
  have hp := Real.pi_pos
  have hcos : 1 / 5 ≤ Real.cos (2 * π / 5) := by
    rw [← Real.sin_pi_div_two_sub, show π / 2 - 2 * π / 5 = π / 10 by ring]
    calc
      (1 : ℝ) / 5 = 2 / π * (π / 10) := by field_simp; norm_num
      _ ≤ Real.sin (π / 10) := Real.mul_le_sin (by linarith) (by linarith)
  by_contra! h
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (show 2 * π / 5 ≤ π by linarith) h
  rw [Real.cos_arccos (by linarith) (by linarith)] at hh
  exact (hu.trans_le hcos).not_ge hh

/-- A positive regular simplex parameter cannot give a cyclic ridge link. -/
theorem regular_ridge_impossible {n : ℕ} {a : ℝ} (hn : 7 ≤ n) (ha : 0 < a) (k : ℕ) :
    (k : ℝ) * regularAngle n a ≠ 2 * π := by
  obtain ⟨hl, hu⟩ := regular_angle_bounds hn ha
  have hp : 0 < regularAngle n a := by linarith [Real.pi_pos]
  rcases le_or_gt k 4 with hk | hk
  · have h : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    exact ne_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hp.le) (by linarith))
  · have h : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    exact ne_of_gt (lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right h hp.le))

/-- The entries `link i v` are fractions of the sphere of directions at site `v`,
    zero for a site outside the chamber. This is the counting step, with each site
    contributing one, even when the chamber volumes are not equal. -/
theorem fan_count {I V : Type*} [Fintype I] [Fintype V]
    (vol : I → ℝ) (link : I → V → ℝ) (hvol : ∀ i, 0 < vol i)
    (hlink : ∀ v, ∑ i, link i v = 1) :
    ∑ i, vol i * ((∑ v, link i v) / vol i) = (Fintype.card V : ℝ) := by
  simp_rw [fun i => mul_div_cancel₀ (∑ v, link i v) (hvol i).ne']
  rw [sum_comm]
  simp [hlink]

/-- Transfer the local comparison to strict global inequality. Only a single ridge
    with total angle `2π` is used, and the comparison may be non-strict on a
    positive fraction of the chambers. -/
theorem strict_fan_transfer {I V : Type*} [Fintype I] [Fintype V]
    {n : ℕ} {a price : ℝ} (hn : 7 ≤ n) (ha : 0 < a)
    (vol : I → ℝ) (link : I → V → ℝ) (angle : I → ℝ) (ridge : Finset I)
    (hvol : ∀ i, 0 < vol i) (hcover : ∑ i, vol i = 1)
    (hlink : ∀ v, ∑ i, link i v = 1) (hturn : ∑ i ∈ ridge, angle i = 2 * π)
    (hbound : ∀ i, price ≤ (∑ v, link i v) / vol i)
    (heq : ∀ i ∈ ridge, price = (∑ v, link i v) / vol i → angle i = regularAngle n a) :
    price < (Fintype.card V : ℝ) := by
  have hex : ∃ i, price < (∑ v, link i v) / vol i := by
    by_contra! hall
    have he : ∀ i ∈ ridge, angle i = regularAngle n a :=
      fun i hi => heq i hi (le_antisymm (hbound i) (hall i))
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul] at hturn
    exact regular_ridge_impossible hn ha ridge.card hturn
  obtain ⟨i, hi⟩ := hex
  calc
    price = (∑ j, vol j) * price := by rw [hcover, one_mul]
    _ = ∑ j, vol j * price := sum_mul _ _ _
    _ < ∑ j, vol j * ((∑ v, link j v) / vol j) :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hvol j).le)
        ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi (hvol i)⟩
    _ = _ := fan_count vol link hvol hlink

end SphericalCovering
