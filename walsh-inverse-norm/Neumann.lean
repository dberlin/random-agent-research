import Walsh

/-!
# The bound above one half, and the trivial bound

* `wnorm_inv_le`: if `A(g) < 2 ĝ(0)` then `g > 0` and `A(1/g) ≤ 1 / (2 ĝ(0) - A(g))`.
* `wnorm_inv_le_of_floor`: if `g ≥ δ > 1/2` and `A(g) ≤ 1` then `A(1/g) ≤ 1 / (2δ - 1)`.
* `wnorm_inv_le_sqrt`: if `|g| ≥ δ > 0` then `A(1/g) ≤ 2^(d/2) / δ`.
-/

namespace WalshInverseNorm

open Finset

variable {d : ℕ}

lemma abs_wc_le_wnorm (g : Cube d → ℝ) (u : Cube d) : |wc g u| ≤ wnorm g :=
  Finset.single_le_sum (f := fun u => |wc g u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)

lemma wc_zero_eq_mean (g : Cube d → ℝ) : wc g 0 = ((2:ℝ) ^ d)⁻¹ * ∑ x, g x := by
  simp [wc, chi_zero_left]

/-- **Inversion above one half** (Neumann-type bound, in closed form). If `A(g) < 2 ĝ(0)`, then
`g` is positive and `A(1/g) ≤ 1 / (2 ĝ(0) - A(g))`. -/
theorem wnorm_inv_le (g : Cube d → ℝ) (h : wnorm g < 2 * wc g 0) :
    (∀ x, 0 < g x) ∧ wnorm (fun x => 1 / g x) ≤ 1 / (2 * wc g 0 - wnorm g) := by
  set a := wc g 0 with ha_def
  have ha : 0 < a := by
    have := abs_wc_le_wnorm g 0
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  set k : Cube d → ℝ := fun x => 1 - g x / a with hk
  have hwck : ∀ u, |wc k u| = |wc g u| / a - if u = 0 then 1 else 0 := by
    intro u
    have : wc k u = (if u = 0 then 1 else 0) - wc g u / a := by
      rw [hk, wc_sub, wc_const]
      congr 1
      rw [show (fun x => g x / a) = fun x => a⁻¹ * g x from funext fun x => by ring, wc_smul]
      ring
    rw [this]
    by_cases hu : u = 0
    · subst hu; simp [← ha_def, ha.ne', abs_of_pos ha]
    · simp [hu, abs_div, abs_of_pos ha]
  have hAk : wnorm k = wnorm g / a - 1 := by
    rw [wnorm]; simp_rw [hwck]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp [wnorm]
  have hAk1 : wnorm k < 1 := by
    rw [hAk, sub_lt_iff_lt_add, div_lt_iff₀ ha]; linarith
  have hpos : ∀ x, 0 < g x := by
    intro x
    have h1 := abs_le_wnorm k x
    have h2 : k x < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt h1 hAk1)
    have : 0 < g x / a := by simp only [hk] at h2; linarith
    exact (div_pos_iff_of_pos_right ha).mp this
  refine ⟨hpos, ?_⟩
  set q : Cube d → ℝ := fun x => a / g x with hq
  have hid : q = fun x => 1 + k x * q x := by
    funext x
    simp only [hq, hk]
    field_simp [(hpos x).ne']
    ring
  have hQ : wnorm q ≤ 1 + wnorm k * wnorm q := by
    calc wnorm q = wnorm (fun x => 1 + k x * q x) := by rw [← hid]
      _ ≤ wnorm (fun _ => (1:ℝ)) + wnorm (fun x => k x * q x) := wnorm_add_le _ _
      _ ≤ 1 + wnorm k * wnorm q := by
          rw [wnorm_const, abs_one]; gcongr; exact wnorm_mul_le _ _
  have hQ' : wnorm q ≤ a / (2 * a - wnorm g) := by
    have hden : 0 < 2 * a - wnorm g := by linarith
    rw [le_div_iff₀ hden]
    rw [hAk] at hQ
    have : wnorm q * (2 - wnorm g / a) ≤ 1 := by nlinarith
    have e : wnorm q * (2 * a - wnorm g) = a * (wnorm q * (2 - wnorm g / a)) := by
      field_simp
    rw [e]; nlinarith
  have hinv : (fun x => 1 / g x) = fun x => a⁻¹ * q x := by
    funext x; simp only [hq]; field_simp
  rw [hinv, wnorm_smul, abs_inv, abs_of_pos ha]
  calc a⁻¹ * wnorm q ≤ a⁻¹ * (a / (2 * a - wnorm g)) := by gcongr
    _ = 1 / (2 * a - wnorm g) := by field_simp

/-- **The regime `δ > 1/2`.** If `g ≥ δ > 1/2` pointwise and `A(g) ≤ 1`, then
`A(1/g) ≤ 1/(2δ - 1)`. -/
theorem wnorm_inv_le_of_floor (g : Cube d → ℝ) (δ : ℝ) (hδ : 1 / 2 < δ)
    (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) :
    wnorm (fun x => 1 / g x) ≤ 1 / (2 * δ - 1) := by
  have hmean : δ ≤ wc g 0 := by
    rw [wc_zero_eq_mean]
    have hs : ∑ _x : Cube d, δ ≤ ∑ x, g x := Finset.sum_le_sum (fun x _ => hg x)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube] at hs
    rw [le_inv_mul_iff₀ two_pow_pos']; linarith
  have hlt : wnorm g < 2 * wc g 0 := by linarith
  refine (wnorm_inv_le g hlt).2.trans ?_
  apply one_div_le_one_div_of_le (by linarith)
  linarith

/-- **The trivial bound** (Parseval and Cauchy–Schwarz): if `|g| ≥ δ > 0` then
`A(1/g) ≤ 2^(d/2) / δ`. -/
theorem wnorm_inv_le_sqrt (g : Cube d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hg : ∀ x, δ ≤ |g x|) :
    wnorm (fun x => 1 / g x) ≤ Real.sqrt (2 ^ d) / δ := by
  rw [le_div_iff₀ hδ]
  apply Real.le_sqrt_of_sq_le
  have h1 := wnorm_sq_le (fun x => 1 / g x)
  have h2 : ∑ x, (1 / g x) ^ 2 ≤ ∑ _x : Cube d, (1 / δ) ^ 2 := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hgx : 0 < |g x| := lt_of_lt_of_le hδ (hg x)
    rw [← sq_abs, abs_div, abs_one]
    gcongr
    exact hg x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube] at h2
  have h3 : wnorm (fun x => 1 / g x) ^ 2 ≤ 2 ^ d * (1 / δ) ^ 2 := h1.trans h2
  calc (wnorm (fun x => 1 / g x) * δ) ^ 2 = wnorm (fun x => 1 / g x) ^ 2 * δ ^ 2 := by ring
    _ ≤ 2 ^ d * (1 / δ) ^ 2 * δ ^ 2 := by gcongr
    _ = 2 ^ d := by field_simp

end WalshInverseNorm
