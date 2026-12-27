module

public import LookupTilt

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators

noncomputable section

section Code

variable {U : Type*} [Fintype U]

/-- Hoeffding's moment generating function bound with arbitrary real coefficients. -/
theorem weighted_mgf [DecidableEq U] (c : U → ℝ) (t : ℝ) :
    (𝔼 y : U → Bool, Real.exp (t * ∑ u, lookupSign (y u) * c u)) ≤
      Real.exp (t ^ 2 / 2 * ∑ u, c u ^ 2) := by
  have h (u : U) : (∑ b : Bool, Real.exp (t * (lookupSign b * c u))) =
      2 * Real.cosh (t * c u) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [lookupSign, ite_true, Bool.false_eq_true, ite_false]
    rw [one_mul, neg_one_mul, mul_neg]
    ring
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun u (b : Bool) => Real.exp (t * (lookupSign b * c u)))]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ Fintype.card U ≠ 0)]
  apply Finset.prod_le_prod₀
  · intro u _
    exact (Real.cosh_pos _).le
  · intro u _
    refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
    congr 1
    ring

/-- A row with entries in `[0,1]` has centred square sum at most its total mass. -/
theorem centered_sq_le (w : U → ℝ) (h0 : ∀ u, 0 ≤ w u) (h1 : ∀ u, w u ≤ 1) :
    ∑ u, (w u - 𝔼 v, w v) ^ 2 ≤ Fintype.card U * 𝔼 v, w v := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp
  have hM : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hs : ∑ u, w u = Fintype.card U * 𝔼 v, w v := by
    rw [Fintype.expect_eq_sum_div_card]
    field_simp
  generalize (𝔼 v, w v) = β at hs ⊢
  have hsq : ∑ u, w u ^ 2 ≤ ∑ u, w u :=
    Finset.sum_le_sum fun u _ => by nlinarith [h0 u, h1 u]
  have e : ∑ u, (w u - β) ^ 2 =
      ∑ u, w u ^ 2 - 2 * β * ∑ u, w u + Fintype.card U * β ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [e, hs]
  nlinarith [mul_nonneg hM.le (sq_nonneg β)]

/-- The adaptive choice of a `[0,1]`-valued row costs the log of the image size plus
one orientation bit, with the variance proxy of the row that was actually chosen. -/
theorem tilted_code [DecidableEq U] (row : (U → Bool) → U → ℝ) (h0 : ∀ y u, 0 ≤ row y u)
    (h1 : ∀ y u, row y u ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    t * (𝔼 y, |∑ u, lookupSign (y u) * (row y u - 𝔼 v, row y v)|) ≤
      Real.log 2 + Real.log (Finset.univ.image row).card +
        t ^ 2 / 2 * Fintype.card U * 𝔼 y, 𝔼 v, row y v := by
  let S := Finset.univ.image row
  let Z (y : U → Bool) (w : U → ℝ) := t * ∑ u, lookupSign (y u) * (w u - 𝔼 v, w v)
  let D (w : U → ℝ) := t ^ 2 / 2 * Fintype.card U * 𝔼 v, w v
  let C := Real.log 2 + Real.log S.card
  have hs : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image row)
  have hmgf : ∀ w ∈ S, ∀ τ : ℝ, τ ^ 2 = t ^ 2 →
      (𝔼 y : U → Bool, Real.exp (τ * ∑ u, lookupSign (y u) * (w u - 𝔼 v, w v))) ≤
        Real.exp (D w) := by
    intro w hw τ hτ
    obtain ⟨y0, -, rfl⟩ := Finset.mem_image.mp hw
    refine (weighted_mgf _ τ).trans (Real.exp_le_exp.mpr ?_)
    rw [hτ]
    have h := centered_sq_le (row y0) (h0 y0) (h1 y0)
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    calc t ^ 2 / 2 * ∑ u, (row y0 u - 𝔼 v, row y0 v) ^ 2
        ≤ t ^ 2 / 2 * (Fintype.card U * 𝔼 v, row y0 v) := mul_le_mul_of_nonneg_left h ht2
      _ = D (row y0) := by simp only [D]; ring
  have hb : (𝔼 y, Real.exp (|Z y (row y)| - D (row y))) ≤ Real.exp C := by
    calc
      _ ≤ 𝔼 y, ∑ w ∈ S, (Real.exp (Z y w) + Real.exp (-Z y w)) * Real.exp (-D w) := by
        apply Finset.expect_le_expect
        intro y _
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        refine (mul_le_mul_of_nonneg_right (Real.exp_abs_le _) (Real.exp_pos _).le).trans ?_
        exact Finset.single_le_sum
          (f := fun w => (Real.exp (Z y w) + Real.exp (-Z y w)) * Real.exp (-D w))
          (fun _ _ => by positivity) (Finset.mem_image_of_mem row (Finset.mem_univ y))
      _ ≤ ∑ _w ∈ S, (2 : ℝ) := by
        rw [Finset.expect_sum_comm]
        apply Finset.sum_le_sum
        intro w hw
        rw [← Finset.expect_mul, Finset.expect_add_distrib]
        have a1 := hmgf w hw t rfl
        have a2 := hmgf w hw (-t) (by ring)
        have e2 : (𝔼 y, Real.exp (-Z y w)) = 𝔼 y : U → Bool,
            Real.exp (-t * ∑ u, lookupSign (y u) * (w u - 𝔼 v, w v)) := by
          simp only [Z, neg_mul]
        rw [e2]
        have hD : Real.exp (D w) * Real.exp (-D w) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc _ ≤ (Real.exp (D w) + Real.exp (D w)) * Real.exp (-D w) :=
              mul_le_mul_of_nonneg_right (add_le_add a1 a2) (Real.exp_pos _).le
          _ = 2 := by rw [← two_mul, mul_assoc, hD, mul_one]
      _ = Real.exp C := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [C]
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hs]
        ring
  have he : (𝔼 y, (|Z y (row y)| - D (row y) - C + 1)) ≤ 1 := by
    refine (Finset.expect_le_expect
      (fun y _ => Real.add_one_le_exp (|Z y (row y)| - D (row y) - C))).trans ?_
    have hx : ∀ y, Real.exp (|Z y (row y)| - D (row y) - C) =
        Real.exp (|Z y (row y)| - D (row y)) / Real.exp C := fun y => Real.exp_sub _ _
    simp only [hx, ← Finset.expect_div]
    exact (div_le_one (Real.exp_pos C)).mpr hb
  simp only [Z, D, C, S, abs_mul, abs_of_nonneg ht, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect] at he
  linarith only [he]

/-- Empirical density of ones in the table. -/
def tableMean (y : U → Bool) : ℝ := 𝔼 u, lookupBit (y u)

/-- Centring at the empirical density is the same as centring the row. -/
theorem centered_identity [Nonempty U] (y : U → Bool) (v : U → ℝ) :
    (𝔼 u, (lookupBit (y u) - tableMean y) * v u) =
      (∑ u, lookupSign (y u) * (v u - 𝔼 a, v a)) / (2 * Fintype.card U) := by
  have hM : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ θ : ℝ, ∑ u, (lookupBit (y u) - θ) * v u =
      ∑ u, lookupBit (y u) * v u - θ * ∑ u, v u := by
    intro θ
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∀ c : ℝ, ∑ u, lookupSign (y u) * (v u - c) =
      2 * ∑ u, lookupBit (y u) * v u - 2 * (∑ u, lookupBit (y u)) * c - ∑ u, v u +
        Fintype.card U * c := by
    intro c
    have e : ∀ u, lookupSign (y u) * (v u - c) =
        2 * (lookupBit (y u) * v u) - 2 * (lookupBit (y u) * c) - v u + c := by
      intro u
      rw [lookupSign_eq_bit]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Fintype.expect_eq_sum_div_card, h1, h2]
  unfold tableMean
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  generalize ∑ u, lookupBit (y u) * v u = Sbv
  generalize ∑ u, lookupBit (y u) = Sb
  generalize ∑ u, v u = Sv
  field_simp
  ring

theorem sum_sign_eq [Nonempty U] (y : U → Bool) :
    ∑ u, lookupSign (y u) = Fintype.card U * (2 * tableMean y - 1) := by
  have hM : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [lookupSign_eq_bit, tableMean, Fintype.expect_eq_sum_div_card,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp

/-- Tables whose density of ones lies in `[1/4, 3/4]`. -/
def goodTable (y : U → Bool) : Prop := 1 / 4 ≤ tableMean y ∧ tableMean y ≤ 3 / 4

open Classical in
def goodInd (y : U → Bool) : ℝ := if goodTable y then 1 else 0

theorem goodInd_pos {y : U → Bool} (h : goodTable y) : goodInd y = 1 := by
  simp [goodInd, h]

theorem goodInd_neg {y : U → Bool} (h : ¬ goodTable y) : goodInd y = 0 := by
  simp [goodInd, h]

theorem goodInd_nonneg (y : U → Bool) : 0 ≤ goodInd y := by
  by_cases h : goodTable y
  · rw [goodInd_pos h]; exact zero_le_one
  · rw [goodInd_neg h]

theorem goodInd_le_one (y : U → Bool) : goodInd y ≤ 1 := by
  by_cases h : goodTable y
  · rw [goodInd_pos h]
  · rw [goodInd_neg h]; exact zero_le_one

/-- Hoeffding's inequality for the density of a uniform table. -/
theorem badTable_prob [DecidableEq U] [Nonempty U] :
    (𝔼 y : U → Bool, (1 - goodInd y)) ≤ 2 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
  have hM : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ y : U → Bool, 1 - goodInd y ≤
      Real.exp (1 / 2 * ∑ u, lookupSign (y u) * 1) * Real.exp (-(Fintype.card U : ℝ) / 4) +
      Real.exp (-(1 / 2) * ∑ u, lookupSign (y u) * 1) *
        Real.exp (-(Fintype.card U : ℝ) / 4) := by
    intro y
    by_cases hg : goodTable y
    · rw [goodInd_pos hg, sub_self]
      positivity
    · rw [goodInd_neg hg, sub_zero]
      simp only [mul_one, ← Real.exp_add, sum_sign_eq]
      have p1 := Real.exp_pos (1 / 2 * ((Fintype.card U : ℝ) * (2 * tableMean y - 1)) +
        -(Fintype.card U : ℝ) / 4)
      have p2 := Real.exp_pos (-(1 / 2) * ((Fintype.card U : ℝ) * (2 * tableMean y - 1)) +
        -(Fintype.card U : ℝ) / 4)
      rcases not_and_or.mp hg with h | h
      · have hm := mul_nonneg hM.le (sub_nonneg.mpr (not_le.mp h).le)
        have h3 : (0 : ℝ) ≤ -(1 / 2) * ((Fintype.card U : ℝ) * (2 * tableMean y - 1)) +
            -(Fintype.card U : ℝ) / 4 := by linarith
        have := Real.one_le_exp h3
        linarith
      · have hm := mul_nonneg hM.le (sub_nonneg.mpr (not_le.mp h).le)
        have h3 : (0 : ℝ) ≤ 1 / 2 * ((Fintype.card U : ℝ) * (2 * tableMean y - 1)) +
            -(Fintype.card U : ℝ) / 4 := by linarith
        have := Real.one_le_exp h3
        linarith
  refine (Finset.expect_le_expect fun y _ => hpt y).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.expect_mul]
  have a1 := weighted_mgf (fun _ : U => (1 : ℝ)) (1 / 2)
  have a2 := weighted_mgf (fun _ : U => (1 : ℝ)) (-(1 / 2))
  have hc : ∀ τ : ℝ, τ ^ 2 = 1 / 4 →
      Real.exp (τ ^ 2 / 2 * ∑ _u : U, (1 : ℝ) ^ 2) * Real.exp (-(Fintype.card U : ℝ) / 4) =
        Real.exp (-(Fintype.card U : ℝ) / 8) := by
    intro τ hτ
    rw [← Real.exp_add, hτ]
    congr 1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  calc _ ≤ Real.exp ((1 / 2 : ℝ) ^ 2 / 2 * ∑ _u : U, (1 : ℝ) ^ 2) *
          Real.exp (-(Fintype.card U : ℝ) / 4) +
        Real.exp ((-(1 / 2) : ℝ) ^ 2 / 2 * ∑ _u : U, (1 : ℝ) ^ 2) *
          Real.exp (-(Fintype.card U : ℝ) / 4) :=
      add_le_add (mul_le_mul_of_nonneg_right a1 (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le)
    _ = 2 * Real.exp (-(Fintype.card U : ℝ) / 8) := by
      rw [hc _ (by norm_num), hc _ (by norm_num)]
      ring

end Code

section Rows

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] {p : ℕ}

/-- Expected absolute correlation of one free-address row with the table, centred
at the empirical density. -/
def centeredRow (V : (U → Bool) → (I → U) → ℝ) (i : I) : ℝ :=
  𝔼 w : (U → Bool) × (I → U),
    |𝔼 u : U, (lookupBit (w.1 u) - tableMean w.1) * V w.1 (Function.update w.2 i u)|

theorem centeredRow_nonneg (V : (U → Bool) → (I → U) → ℝ) (i : I) : 0 ≤ centeredRow V i :=
  Finset.expect_nonneg fun _ _ => abs_nonneg _

/-- A bounded multiplier may depend on everything except the resampled address. -/
theorem centeredRow_mul_le [Nonempty U] (V : (U → Bool) → (I → U) → ℝ) (i : I)
    (a : (U → Bool) → (I → U) → ℝ) (ha : ∀ y x u, a y (Function.update x i u) = a y x)
    {G : ℝ} (hg : ∀ y x, |a y x| ≤ G) :
    |𝔼 w : (U → Bool) × (I → U),
      (lookupBit (w.1 (w.2 i)) - tableMean w.1) * a w.1 w.2 * V w.1 w.2| ≤
      G * centeredRow V i := by
  rw [expect_resampleAddress i, centeredRow, Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  rintro ⟨y, x⟩ -
  simp only [Function.update_self, ha, mul_right_comm (lookupBit _ - tableMean _) (a y x),
    ← Finset.expect_mul, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg y x) (abs_nonneg _)

private theorem opt_bound {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → x ≤ a / t + t * b) : x ^ 2 ≤ 4 * a * b := by
  rcases hx.eq_or_lt with rfl | hx
  · nlinarith [mul_nonneg ha hb]
  rcases hb.eq_or_lt with rfl | hb
  · exfalso
    have ht : 0 < 2 * (a + 1) / x := by positivity
    have h1 := h _ ht
    have e : a / (2 * (a + 1) / x) = a * x / (2 * (a + 1)) := by field_simp
    rw [mul_zero, add_zero, e] at h1
    have h2 : a * x / (2 * (a + 1)) ≤ x / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have ht : 0 < x / (2 * b) := by positivity
    have h1 := h _ ht
    have e : x / (2 * b) * b = x / 2 := by field_simp
    have e2 : a / (x / (2 * b)) = 2 * a * b / x := by field_simp
    rw [e, e2] at h1
    have h2 : x / 2 ≤ 2 * a * b / x := by linarith
    rw [le_div_iff₀ hx] at h2
    nlinarith

/-- The centred row correlation is at most `√(H α / (2M))`, where `H` is the mean
description cost in nats over the restrictions on which the row is not constant and
`α` is the mean of the event. -/
theorem centeredRow_le [Nonempty U] (V : (U → Bool) → (I → U) → ℝ)
    (h0 : ∀ y x, 0 ≤ V y x) (h1 : ∀ y x, V y x ≤ 1) (i : I)
    (h : (I → U) → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hrow : ∀ x, (∀ y u u', V y (Function.update x i u) = V y (Function.update x i u')) ∨
      Real.log 2 + Real.log (lookupRowCount V i x) ≤ h x) :
    centeredRow V i ≤ Real.sqrt ((𝔼 x, h x) * (𝔼 w : (U → Bool) × (I → U), V w.1 w.2) /
      (2 * Fintype.card U)) := by
  have hM : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  let row (x : I → U) (y : U → Bool) (u : U) := V y (Function.update x i u)
  let Sx (x : I → U) (y : U → Bool) :=
    |∑ u, lookupSign (y u) * (row x y u - 𝔼 v, row x y v)|
  let Q := 𝔼 x, 𝔼 y, Sx x y
  have hα : (𝔼 w : (U → Bool) × (I → U), V w.1 w.2) = 𝔼 x, 𝔼 y, 𝔼 v, row x y v := by
    rw [expect_resampleAddress i, ← Finset.univ_product_univ, Finset.expect_product,
      Finset.expect_comm]
  have hc : centeredRow V i = Q / (2 * Fintype.card U) := by
    unfold centeredRow
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    simp only [Q, Sx, row, centered_identity, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Fintype.card U), ← Finset.expect_div]
  have hpt : ∀ t : ℝ, 0 ≤ t → ∀ x, t * (𝔼 y, Sx x y) ≤
      h x + t ^ 2 / 2 * Fintype.card U * 𝔼 y, 𝔼 v, row x y v := by
    intro t ht x
    have hβ : 0 ≤ 𝔼 y, 𝔼 v, row x y v :=
      Finset.expect_nonneg fun y _ => Finset.expect_nonneg fun v _ => h0 _ _
    rcases hrow x with hconst | hcount
    · have hz : ∀ y, Sx x y = 0 := by
        intro y
        have hu : ∀ u, row x y u - 𝔼 v, row x y v = 0 := by
          intro u
          have hm : (𝔼 v, row x y v) = row x y u := by
            rw [← Fintype.expect_const (ι := U) (row x y u)]
            exact Finset.expect_congr rfl fun v _ => hconst y v u
          rw [hm, sub_self]
        simp only [Sx, hu, mul_zero, Finset.sum_const_zero, abs_zero]
      simp only [hz, Fintype.expect_const, mul_zero]
      have h2 : 0 ≤ t ^ 2 / 2 * (Fintype.card U : ℝ) := by positivity
      linarith [hh x, mul_nonneg h2 hβ]
    · have h2 := tilted_code (row x) (fun y u => h0 _ _) (fun y u => h1 _ _) t ht
      exact h2.trans (add_le_add hcount le_rfl)
  have hall : ∀ t : ℝ, 0 ≤ t → t * Q ≤ (𝔼 x, h x) + t ^ 2 / 2 * Fintype.card U *
      (𝔼 w : (U → Bool) × (I → U), V w.1 w.2) := by
    intro t ht
    have h2 := Finset.expect_le_expect (s := Finset.univ) fun x _ => hpt t ht x
    simp only [← Finset.mul_expect, Finset.expect_add_distrib] at h2
    rw [hα]
    exact h2
  have hH : 0 ≤ 𝔼 x, h x := Finset.expect_nonneg fun x _ => hh x
  have hα0 : 0 ≤ 𝔼 w : (U → Bool) × (I → U), V w.1 w.2 :=
    Finset.expect_nonneg fun w _ => h0 _ _
  generalize (𝔼 x, h x) = H at hall hH ⊢
  generalize (𝔼 w : (U → Bool) × (I → U), V w.1 w.2) = α at hall hα0 ⊢
  have hopt := opt_bound (x := centeredRow V i) (a := H / (2 * Fintype.card U)) (b := α / 4)
    (centeredRow_nonneg V i) (by positivity) (by positivity) (by
      intro t ht
      have h2 := hall t ht.le
      rw [hc]
      have e1 : Q / (2 * (Fintype.card U : ℝ)) = t * Q / (2 * Fintype.card U * t) := by
        field_simp
      have e2 : H / (2 * (Fintype.card U : ℝ)) / t + t * (α / 4) =
          (H + t ^ 2 / 2 * Fintype.card U * α) / (2 * Fintype.card U * t) := by
        field_simp
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h2 (by positivity))
  apply Real.le_sqrt_of_sq_le
  refine hopt.trans (le_of_eq ?_)
  field_simp

open Classical in
private theorem tele_alg {n : ℕ} (g P μ v : ℝ) (c d : Fin n → ℝ) :
    g * ((P + ∑ j, c j * d j) - μ) * v = g * (P - μ) * v + ∑ j, c j * (g * d j) * v := by
  have h : ∑ j, c j * (g * d j) * v = g * (∑ j, c j * d j) * v := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

/-- Telescoping on the good tables: the centred target against a `[0,1]`-valued
event costs the mixing error plus the centred row correlations of the selected
addresses. -/
theorem goodCovariance_le [NeZero p] [Nonempty U] (f : ZMod p → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (K L : List I) (hd : L.Nodup) (hdis : ∀ i ∈ L, i ∉ K)
    (V : (U → Bool) → (I → U) → ℝ) (h0 : ∀ y x, 0 ≤ V y x) (h1 : ∀ y x, V y x ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ L, centeredRow V i ≤ R) :
    |𝔼 w : (U → Bool) × (I → U), goodInd w.1 *
        (f (lookupSum (w.1 ∘ w.2) (K ++ L)) - 𝔼 z, f z) * V w.1 w.2| ≤
      2 * tiltDecay p L.length + 2 * tiltCap p * R := by
  let A (w : (U → Bool) × (I → U)) : ℝ := goodInd w.1 *
      ((tiltStep (tableMean w.1))^[L.length] f (lookupSum (w.1 ∘ w.2) K) - 𝔼 z, f z) *
        V w.1 w.2
  let a (j : Fin L.length) (y : U → Bool) (x : I → U) : ℝ := goodInd y *
      tiltGradient ((tiltStep (tableMean y))^[L.length - (j.val + 1)] f)
        (lookupSum (y ∘ x) K + lookupSum (y ∘ x) (L.take j.val))
  have key : ∀ w : (U → Bool) × (I → U), goodInd w.1 *
        (f (lookupSum (w.1 ∘ w.2) (K ++ L)) - 𝔼 z, f z) * V w.1 w.2 =
      A w + ∑ j : Fin L.length,
        (lookupBit (w.1 (w.2 (L.get j))) - tableMean w.1) * a j w.1 w.2 * V w.1 w.2 := by
    intro w
    have happ : lookupSum (p := p) (w.1 ∘ w.2) (K ++ L) =
        lookupSum (w.1 ∘ w.2) K + lookupSum (w.1 ∘ w.2) L := by simp [lookupSum]
    rw [happ, tiltTelescope (tableMean w.1) f]
    exact tele_alg _ _ _ _ _ _
  rw [Finset.expect_congr rfl fun w _ => key w, Finset.expect_add_distrib,
    Finset.expect_sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    rintro ⟨y, x⟩ -
    simp only [A]
    by_cases hg : goodTable y
    · rw [goodInd_pos hg, one_mul, abs_mul, abs_of_nonneg (h0 y x)]
      have h2 := tiltStep_sub_mean_le hg.1 hg.2 f hf L.length (lookupSum (y ∘ x) K)
      calc _ ≤ (tiltDecay p L.length * 2) * 1 :=
            mul_le_mul h2 (h1 y x) (h0 y x) (mul_nonneg (tiltDecay_nonneg _ _) zero_le_two)
        _ = 2 * tiltDecay p L.length := by ring
    · rw [goodInd_neg hg, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg zero_le_two (tiltDecay_nonneg _ _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ j : Fin L.length, |𝔼 w : (U → Bool) × (I → U),
        (lookupBit (w.1 (w.2 (L.get j))) - tableMean w.1) * a j w.1 w.2 * V w.1 w.2| ≤
        (2 * tiltDecay p (L.length - (j.val + 1))) * R := by
      intro j
      refine (centeredRow_mul_le V (L.get j) (a j) ?_ ?_).trans
        (mul_le_mul_of_nonneg_left (hr _ (L.get_mem j))
          (mul_nonneg zero_le_two (tiltDecay_nonneg _ _)))
      · intro y x u
        simp only [a]
        rw [lookupSum_update _ _ _ (hdis _ (L.get_mem j)), lookupPrefix_update _ _ _ hd]
      · intro y x
        simp only [a]
        by_cases hg : goodTable y
        · rw [goodInd_pos hg, one_mul]
          have h2 := tiltGradient_le hg.1 hg.2 f hf (L.length - (j.val + 1))
            (lookupSum (y ∘ x) K + lookupSum (y ∘ x) (L.take j.val))
          linarith
        · rw [goodInd_neg hg, zero_mul, abs_zero]
          exact mul_nonneg zero_le_two (tiltDecay_nonneg _ _)
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum : ∑ j : Fin L.length, tiltDecay p (L.length - (j.val + 1)) =
        ∑ k ∈ Finset.range L.length, tiltDecay p k := by
      rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm
        (fun j : Fin L.length => tiltDecay p j.val)]
      exact Finset.sum_congr rfl fun j _ => by simp [Fin.val_rev]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tiltDecay_sum_le p L.length) zero_le_two) hR

end Rows

end

end PrimeLookup
