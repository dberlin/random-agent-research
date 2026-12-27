module

public import Thm7_ShortScale

/-! # Parameter inequalities for assertions (i) and (ii) -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Filter

noncomputable section

def shortK (d₀ n q : ℕ) (H : ℝ) := (d₀ : ℝ) + (1 + 2 * ((n : ℝ)+1)) * d₀ *
  Real.log ((max 4 q : ℕ) : ℝ) + H + Real.log (q + 2) + 1

theorem shortK_ge (d₀ n q : ℕ) {H : ℝ} (hH : 0 ≤ H) : 1 ≤ shortK d₀ n q H := by
  have hq : (1 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 4 q by omega)
  have h1 := Real.log_nonneg hq
  have h2 : 0 ≤ Real.log ((q : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  unfold shortK; exact le_add_of_nonneg_left (by positivity)

theorem short_budget {p : SelPar} {B n q : ℕ} {K H L D : ℝ} (hH : 0 ≤ H)
    (hK : K = shortK p.d₀ n q H) (hu : 1 ≤ p.u₀) (hB : 0 < B)
    (hD : K * (1 + (p.T : ℝ)) * p.u₀ * B + L ≤ D) :
    (p.d₀ : ℝ) * p.u₀ * B * Real.log 2 +
      (1 + 2 * ((n : ℝ)+1) * p.T) * (p.d₀ * p.u₀ * (B : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ) +
      H * B * Real.log 2 + L + Real.log (q + 2) + p.u₀ * (B : ℝ) * Real.log 2 ≤ D := by
  let U := (1 + (p.T : ℝ)) * p.u₀ * B
  have huR : (1 : ℝ) ≤ p.u₀ := by exact_mod_cast hu
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hq : (1 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 4 q by omega)
  have h1 := Real.log_nonneg hq
  have h2 : 0 ≤ Real.log ((q : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hU : p.u₀ * (B : ℝ) ≤ U := by unfold U; nlinarith [show (0 : ℝ) ≤ p.T * p.u₀ * (B : ℝ) by positivity]
  have hbU : (B : ℝ) ≤ U := (le_mul_of_one_le_left (by positivity) huR).trans hU
  have a1 : (p.d₀ : ℝ) * p.u₀ * B * Real.log 2 ≤ p.d₀ * U := by
    refine (mul_le_of_le_one_right (by positivity) hlog).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
  have a2 : (1 + 2 * ((n : ℝ)+1) * p.T) * (p.d₀ * p.u₀ * (B : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ) ≤
      (1 + 2 * ((n : ℝ)+1)) * p.d₀ * Real.log ((max 4 q : ℕ) : ℝ) * U := by
    unfold U
    linarith only [show 0 ≤ ((p.T : ℝ) + 2 * ((n : ℝ)+1)) * p.d₀ * p.u₀ * B *
      Real.log ((max 4 q : ℕ) : ℝ) by positivity]
  have a3 := (mul_le_of_le_one_right (by positivity : 0 ≤ H * B) hlog).trans
    (mul_le_mul_of_nonneg_left hbU hH)
  have a4 := le_mul_of_one_le_right h2 (hBR.trans hbU)
  have a5 := (mul_le_of_le_one_right (by positivity : 0 ≤ p.u₀ * (B : ℝ)) hlog).trans hU
  have hD' : shortK p.d₀ n q H * U + L ≤ D := by rw [← hK]; unfold U; linarith only [hD]
  unfold shortK at hD'
  linarith only [a1,a2,a3,a4,a5,hD']

theorem short_theta {a ε C₀ c₀ K X : ℝ} {b B : ℕ} {p : SelPar}
    (hC : 0 < C₀) (hc : 0 < c₀) (hK : 1 ≤ K) (hb : 1 ≤ (b : ℝ))
    (ha : 8*a ≤ ε) (hu : 1 ≤ p.u₀)
    (hB1 : c₀ * 2^b / b ≤ B) (hB2 : (B : ℝ) ≤ C₀ * 2^b / b)
    (hs : 64 * C₀ * K * (1 + (p.T : ℝ)) * p.u₀ * ((b : ℝ)^a)^4 ≤ b)
    (hx : 64 * C₀ * X / c₀ ≤ (b : ℝ)^(4*a)) :
    ∃ θ : ℝ, 4 ≤ θ ∧ 4 * θ * ((b : ℝ)^a)^4 * B ≤ 2^b ∧
      K * (1 + (p.T : ℝ)) * p.u₀ * B + X * 2^b / (b : ℝ)^ε ≤ θ * B / 8 := by
  have hb0 : 0 < (b : ℝ) := by linarith
  let R := (b : ℝ)^a
  have hR : 0 < R := by unfold R; positivity
  have hRe : R^4 * R^4 ≤ (b : ℝ)^ε := by
    rw [← pow_add, show (4:ℕ)+4 = 8 by norm_num]
    unfold R
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow_of_exponent_le hb (by push_cast; linarith)
  have hx' : 64 * C₀ * X ≤ c₀ * R^4 := by
    have he : (b : ℝ)^(4*a) = R^4 := by
      unfold R; rw [mul_comm, Real.rpow_mul hb0.le]; norm_num
    rw [he, div_le_iff₀ hc] at hx; linarith only [hx]
  let θ := (b : ℝ) / (4 * C₀ * R^4)
  have h1 : K * (1 + (p.T : ℝ)) * p.u₀ ≤ θ / 16 := by
    unfold θ; rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    unfold R; linarith only [hs]
  have h1' : 1 ≤ K * (1 + (p.T : ℝ)) * p.u₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (by simp)) (by exact_mod_cast hu)
  refine ⟨θ, by linarith only [h1,h1'], ?_, ?_⟩
  · change 4 * θ * R^4 * B ≤ (2 : ℝ)^b
    unfold θ
    have he : 4 * ((b : ℝ) / (4 * C₀ * R^4)) * R^4 * B = (B : ℝ) * b / C₀ := by field_simp
    rw [he, div_le_iff₀ hC]
    linarith only [(le_div_iff₀ hb0).mp hB2]
  · have hh : X * 2^b / (b : ℝ)^ε ≤ θ * B / 16 := by
      unfold θ
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1a : 64 * C₀ * X * R^4 ≤ c₀ * (b : ℝ)^ε := by
        linarith only [mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ R^4),
          mul_le_mul_of_nonneg_left hRe hc.le]
      linarith only [mul_le_mul_of_nonneg_right h1a (by positivity : (0 : ℝ) ≤ 2^b),
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hb0).mp hB1) (by positivity : (0 : ℝ) ≤ (b : ℝ)^ε)]
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) B), hh]

theorem short_tail (B b v nd : ℕ) (N : ℝ) (hv : (v : ℝ) ≤ (b : ℝ) / 4)
    (hnd : (B : ℝ) / 16 ≤ nd) (hN : N + 3 + B ≤ (B : ℝ) * b / 256) :
    (2 : ℝ) ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd ≤ Real.exp (-(N + 3)) := by
  have hbase : Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b ≤ Real.exp (-((b : ℝ) / 16)) := by
    calc Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b
        ≤ Real.exp ((b : ℝ) / 4) * Real.exp (-5 / 16) ^ b :=
          mul_le_mul (Real.exp_le_exp.2 hv) (pow_le_pow_left₀ (by positivity) d5n_flag b)
            (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 B)
    (pow_le_pow_left₀ (by positivity) hbase nd) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hN, mul_le_mul_of_nonneg_right hnd (Nat.cast_nonneg (α := ℝ) b)]

theorem short_final {E F N J : ℝ} (hE : E ≤ Real.exp (-(N+3))) (hF : F ≤ Real.exp (-(N+3)))
    (hJ : J ≤ -(N+3)) : E + F + Real.exp J ≤ Real.exp (-N) := by
  have h3 := Real.exp_le_exp.mpr hJ
  have he : Real.exp (-(N+3)) = Real.exp (-N) * Real.exp (-3) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith only [hE,hF,h3,he,mul_le_mul_of_nonneg_left d5n_exp_three (Real.exp_pos (-N)).le,
    Real.exp_pos (-N)]

end

end SelectiveLookup.Thm7
