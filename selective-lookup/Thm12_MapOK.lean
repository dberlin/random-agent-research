module

public import Thm12_Scale

/-!
# Theorem 12: the maps of all scales from two conditions

`Thm12.map_ok`: with the constant `cOf C = 2^13 (C+2)` the six numerical
hypotheses of `Thm12.map_scale` follow from `n ≤ C M`, `16 ≤ L`, `L^1.3 ≤ M`
and `L^(-1/16) ≤ γ`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (wt)

/-- The width constant of the maps. -/
def cOf (C : ℝ) : ℝ := 2 ^ 13 * (C + 2)

theorem rpow_sixteenth (L : ℝ) (hL : 0 ≤ L) (k : ℕ) :
    (L ^ (1 / 16 : ℝ)) ^ k = L ^ ((k : ℝ) / 16) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  ring_nf

set_option maxHeartbeats 2000000 in
/-- **The maps of one scale exist under simple conditions.** -/
theorem map_ok (n : ℕ) (C M L γ : ℝ) (hC : 0 ≤ C) (hn : (n : ℝ) ≤ C * M) (hM : 0 < M)
    (hL : 16 ≤ L) (hLM : L ^ (1.3 : ℝ) ≤ M) (hγ : L ^ (-(1 / 16 : ℝ)) ≤ γ) :
    ∃ (f : Fin n → Fin 16 → Fin (vS (cOf C) M L)) (h : Fin (vS (cOf C) M L) →
      Fin (KS (cOf C) M L) → Fin (vS (cOf C) M L)),
      ∀ X : Fin n → Bool, WS M L ≤ wt X → wt X ≤ TS M L →
        |(∑ p : Fin (vS (cOf C) M L), tableSign (mapVal f h X p)) /
          (vS (cOf C) M L : ℝ)| ≤ γ := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set e : ℝ := L ^ (1 / 16 : ℝ) with he
  clear_value e
  have he0 : 0 < e := he ▸ Real.rpow_pos_of_pos hL0 _
  have he1 : 1 ≤ e := he ▸ Real.one_le_rpow hL1 (by norm_num)
  have hLe : L = e ^ 16 := by
    rw [he, rpow_sixteenth L hL0.le 16]; norm_num
  have h34 : L ^ (3 / 4 : ℝ) = e ^ 12 := by
    rw [he, rpow_sixteenth L hL0.le 12]; norm_num
  have hinv : L ^ (-(1 / 16 : ℝ)) = 1 / e := by
    rw [Real.rpow_neg hL0.le, inv_eq_one_div, he]
  -- `L^0.3 ≥ 2`
  have h03 : (2 : ℝ) ≤ L ^ (0.3 : ℝ) := by
    have h1 : (16 : ℝ) ^ (0.3 : ℝ) ≤ L ^ (0.3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hL (by norm_num)
    have h2 : (16 : ℝ) ^ (0.3 : ℝ) = 2 ^ (1.2 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (1.2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h3
    linarith
  have h13 : L ^ (1.3 : ℝ) = L * L ^ (0.3 : ℝ) := by
    rw [show (1.3 : ℝ) = 1 + 0.3 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have h03pos : (0 : ℝ) < L ^ (0.3 : ℝ) := by linarith
  set x : ℝ := M / L with hxdef
  clear_value x
  have hxL : M = x * L := by rw [hxdef]; field_simp
  have hx2 : 2 ≤ x := by
    rw [hxdef, le_div_iff₀ hL0]
    nlinarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hc1 : cOf C = 2 ^ 13 * (C + 2) := rfl
  have hc1pos : 0 < cOf C := by rw [hc1]; positivity
  -- `c₁ M / L^(3/4) = c₁ x e^4`
  have hv : cOf C * M / L ^ (3 / 4 : ℝ) = cOf C * x * e ^ 4 := by
    rw [h34, hxL, hLe]
    field_simp
  have he4 : 1 ≤ e ^ 4 := one_le_pow₀ he1
  -- `n + x + 1 ≤ (C+2) L x`
  have hnx : (n : ℝ) + (x + 1) ≤ (C + 2) * L * x := by
    rw [hxL] at hn
    nlinarith
  refine map_scale n (cOf C) M L γ ?_ hM hL1 hc1pos ?_ ?_ ?_ ?_ ?_ ?_
  · -- `γ > 0`
    rw [hinv] at hγ
    exact lt_of_lt_of_le (by positivity) hγ
  · -- (a)
    rw [← hxdef, hv]
    have : (129 : ℝ) * x ≤ cOf C * x * e ^ 4 := by
      have h1 : (129 : ℝ) ≤ cOf C := by rw [hc1]; nlinarith
      have h2 : (129 : ℝ) * x ≤ cOf C * x := by nlinarith
      nlinarith
    linarith
  · -- (b)
    rw [h13, ← hxdef]
    have h1 : M / (L * L ^ (0.3 : ℝ)) = x / L ^ (0.3 : ℝ) := by
      rw [hxdef]; field_simp
    rw [h1, div_add_one h03pos.ne', div_le_iff₀ h03pos]
    nlinarith
  · -- (c)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · -- (d)
    rw [← hxdef, hv]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + (x + 1) := by positivity
    have h1 : (x + 1) ^ 3 ≤ 8 * x ^ 3 := by
      calc (x + 1) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ = 8 * x ^ 3 := by ring
    have h2 : (2 : ℝ) ^ 47 * ((n : ℝ) + (x + 1)) * (x + 1) ^ 3 ≤
        2 ^ 47 * ((C + 2) * L * x) * (8 * x ^ 3) := by
      have := mul_le_mul hnx h1 (by positivity) (by positivity)
      nlinarith
    refine h2.trans ?_
    have h3 : (cOf C * x * e ^ 4) ^ 4 = cOf C ^ 4 * x ^ 4 * L := by
      rw [hLe]; ring
    rw [h3, hc1]
    have hC2 : (1 : ℝ) ≤ C + 2 := by linarith
    have h4 : (C + 2) ≤ (C + 2) ^ 4 := by
      calc (C + 2) = (C + 2) * 1 := by ring
        _ ≤ (C + 2) * (C + 2) ^ 3 := by
          exact mul_le_mul_of_nonneg_left (one_le_pow₀ hC2) (by linarith)
        _ = (C + 2) ^ 4 := by ring
    have h5 : (0 : ℝ) ≤ x ^ 4 * L := by positivity
    calc (2 : ℝ) ^ 47 * ((C + 2) * L * x) * (8 * x ^ 3) = 2 ^ 50 * (C + 2) * (x ^ 4 * L) := by
          ring
      _ ≤ 2 ^ 52 * (C + 2) ^ 4 * (x ^ 4 * L) := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) h5
      _ = (2 ^ 13 * (C + 2)) ^ 4 * x ^ 4 * L := by ring
  · -- (e)
    rw [hinv] at hγ
    have hu : e ≤ L ^ (0.2 : ℝ) := by
      rw [he]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hu0 : 0 ≤ L ^ (0.2 : ℝ) := by linarith
    have h1 : 2 * e ≤ Real.exp (16 * L ^ (0.2 : ℝ)) := by
      have := Real.add_one_le_exp (16 * L ^ (0.2 : ℝ))
      linarith
    have h2 : Real.exp (-(16 * L ^ (0.2 : ℝ))) ≤ 1 / (2 * e) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h1
    refine h2.trans ?_
    rw [show 1 / (2 * e) = (1 / e) / 2 by field_simp]
    linarith
  · -- (f)
    rw [← hxdef, hv]
    set Q : ℝ := (C + 2) * L with hQ
    clear_value Q
    have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith
    have hbase0 : 0 ≤ ((n : ℝ) + (x + 1)) / x := by positivity
    have hbase : ((n : ℝ) + (x + 1)) / x ≤ Q := by
      rw [div_le_iff₀ hx0]; exact hnx
    have hγ2 : 1 / e ^ 2 ≤ γ ^ 2 := by
      rw [hinv] at hγ
      have := pow_le_pow_left₀ (by positivity) hγ 2
      rwa [div_pow, one_pow] at this
    have hexp2 : cOf C * x * e ^ 2 ≤ cOf C * x * e ^ 4 * γ ^ 2 := by
      have hne : e ^ 2 * (1 / e ^ 2) = 1 := by rw [mul_one_div, div_self (by positivity)]
      calc cOf C * x * e ^ 2 = cOf C * x * e ^ 2 * (e ^ 2 * (1 / e ^ 2)) := by rw [hne, mul_one]
        _ = cOf C * x * e ^ 4 * (1 / e ^ 2) := by ring
        _ ≤ cOf C * x * e ^ 4 * γ ^ 2 := mul_le_mul_of_nonneg_left hγ2 (by positivity)
    have hlogL : Real.log L ≤ 16 * e ^ 2 := by
      have h0 : Real.log L = 16 * Real.log e := by rw [hLe, Real.log_pow]; norm_num
      have h1 := Real.log_le_sub_one_of_pos he0
      have h2 : e ≤ e ^ 2 := by rw [sq]; exact le_mul_of_one_le_left he0.le he1
      rw [h0]
      linarith only [h1, h2]
    have hlogC : Real.log (C + 2) ≤ C + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < C + 2 by linarith only [hC])
      linarith only [this]
    have hlogQ : Real.log Q = Real.log (C + 2) + Real.log L := by
      rw [hQ, Real.log_mul (ne_of_gt (by linarith only [hC])) hL0.ne']
    have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have he2 : 1 ≤ e ^ 2 := one_le_pow₀ he1
    have hkey : (x + 1) + (x + 1) * Real.log Q - cOf C * x * e ^ 4 * γ ^ 2 / 8 ≤ -1 := by
      have h2 : 1 + Real.log Q ≤ C + 2 + 16 * e ^ 2 := by
        linarith only [hlogQ, hlogL, hlogC]
      have h3 : x + 1 ≤ 2 * x := by linarith only [hx1]
      have h1 : (x + 1) * (1 + Real.log Q) ≤ 2 * x * (C + 2 + 16 * e ^ 2) :=
        mul_le_mul h3 h2 (by linarith only [hlogQ0]) (by linarith only [hx1])
      have h7 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ 2 * C + 5 by linarith only [hC])
      have h8 := mul_nonneg hC (show (0 : ℝ) ≤ e ^ 2 by positivity)
      have h5 : 2 * (C + 2 + 16 * e ^ 2) + 1 ≤ 2 ^ 10 * (C + 2) * e ^ 2 := by
        linarith only [h7, h8, he2]
      have h6 : x * (2 * (C + 2 + 16 * e ^ 2) + 1) ≤ x * (2 ^ 10 * (C + 2) * e ^ 2) :=
        mul_le_mul_of_nonneg_left h5 hx0.le
      have h4 : 2 * x * (C + 2 + 16 * e ^ 2) + 1 ≤ cOf C * x * e ^ 2 / 8 := by
        rw [hc1]
        linarith only [h6, hx1]
      linarith only [h1, h4, hexp2]
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith only [this]
    have hTS : (TS M L : ℝ) ≤ x + 1 := by
      have := TS_lt M L (div_pos hM hL0).le
      rw [← hxdef] at this
      exact this.le
    have hpow1 : (((n : ℝ) + (x + 1)) / x) ^ (TS M L) ≤ Real.exp ((x + 1) * Real.log Q) := by
      refine (pow_le_pow_left₀ hbase0 hbase _).trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hQ1])]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_nonneg hQ1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hTS this
    calc Real.exp (x + 1) * (((n : ℝ) + (x + 1)) / x) ^ (TS M L) *
          (2 * Real.exp (-(cOf C * x * e ^ 4 * γ ^ 2 / 8)))
        ≤ Real.exp (x + 1) * Real.exp ((x + 1) * Real.log Q) *
          (2 * Real.exp (-(cOf C * x * e ^ 4 * γ ^ 2 / 8))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (Real.exp_pos _).le)
            (by positivity)
      _ = 2 * Real.exp ((x + 1) + (x + 1) * Real.log Q - cOf C * x * e ^ 4 * γ ^ 2 / 8) := by
          rw [show (x + 1) + (x + 1) * Real.log Q - cOf C * x * e ^ 4 * γ ^ 2 / 8 =
            (x + 1) + (x + 1) * Real.log Q + -(cOf C * x * e ^ 4 * γ ^ 2 / 8) by ring,
            Real.exp_add ((x + 1) + (x + 1) * Real.log Q), Real.exp_add (x + 1) ((x + 1) * Real.log Q)]
          ring
      _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkey) (by norm_num)
      _ < 1 := by
          have h1 : Real.exp (-1) < Real.exp (-Real.log 2) :=
            Real.exp_lt_exp.mpr (by linarith only [hlog2])
          rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h1
          linarith only [h1]

end Thm12

end

end SelectiveLookup
