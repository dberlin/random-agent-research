module

public import Theorem12Statement
public import Thm12_Num

/-!
# Theorem 12: the regime of the last sentence

`theorem12Regime : Theorem12Regime`. For fixed `λ, Δ > 0` and `A ≥ λ`, for all
large `b` every `a ≥ M/b^A` with `4h ≤ m` satisfies
`p_* = m - 2h ≥ m/2 ≥ max(m b^(-λ/40), (√2+Δ)√M)`, and `2^(-c p_*) ≤ ε`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

/-- `m ≥ M/b^A - 1` whenever `a ≥ M/b^A` and `λ ≤ A`. -/
theorem m_ge (lam A : ℝ) (_hlam : 0 < lam) (hlamA : lam ≤ A) (b a : ℕ) (hb : 1 ≤ b)
    (ha : (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ a) :
    (2 : ℝ) ^ b / (b : ℝ) ^ A - 1 ≤ (mOf lam b a : ℝ) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hbA : (b : ℝ) ^ lam ≤ (b : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le hb1 hlamA
  have hblam : (0 : ℝ) < (b : ℝ) ^ lam := Real.rpow_pos_of_pos hb0 lam
  have hdiv : (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ (2 : ℝ) ^ b / (b : ℝ) ^ lam :=
    div_le_div_of_nonneg_left (by positivity) hblam hbA
  have hcap : (2 : ℝ) ^ b / (b : ℝ) ^ lam - 1 ≤ (capH lam b : ℝ) := by
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ b / (b : ℝ) ^ lam)
    unfold capH
    linarith
  unfold mOf
  rw [Nat.cast_min]
  refine le_min (by linarith) (by linarith)

end Thm12

open Thm12

/-- **The regime of the last sentence of Theorem 12.** -/
theorem theorem12Regime : Theorem12Regime := by
  intro lam Δ A hlam hΔ hlamA c ε hc hε
  have hA0 : 0 < A := lt_of_lt_of_le hlam hlamA
  -- the probe allowance threshold
  set K0 : ℝ := |Real.logb 2 (1 / ε)| / c with hK0
  have hK0nn : 0 ≤ K0 := by rw [hK0]; positivity
  -- eventual facts
  obtain ⟨N1, hN1⟩ := Thm12.ev_const_le_rpow (lam / 40) 2 (by positivity)
  obtain ⟨N2, hN2⟩ := Thm12.ev_rpow_le_two_pow A
    (4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) (1 / 2) (by norm_num)
  obtain ⟨N3, hN3⟩ := Thm12.ev_log_le_rpow 1 (2 * A / Real.log 2) one_pos
  refine ⟨max (max N1 N2) (max N3 2), fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hbN1 : N1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbN2 : N2 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbN3 : N3 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbr1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbr0 : (0 : ℝ) < b := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlogb : (0 : ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb2)
  have hbA : (0 : ℝ) < (b : ℝ) ^ A := Real.rpow_pos_of_pos hbr0 A
  constructor
  · -- `A ≤ b / (2 log₂ b)`
    have h := hN3 b hbN3
    rw [Real.rpow_one] at h
    have hlogble : 2 * A / Real.log 2 * (1 + Real.log b) ≤ b := h
    have hA2 : 2 * A * Real.log b ≤ (b : ℝ) * Real.log 2 := by
      have h2 : 2 * A / Real.log 2 * Real.log b ≤ 2 * A / Real.log 2 * (1 + Real.log b) := by
        have : (0 : ℝ) ≤ 2 * A / Real.log 2 := by positivity
        nlinarith
      have h3 : 2 * A / Real.log 2 * Real.log b ≤ (b : ℝ) := le_trans h2 hlogble
      have h4 := mul_le_mul_of_nonneg_right h3 hlog2.le
      calc 2 * A * Real.log b = 2 * A / Real.log 2 * Real.log b * Real.log 2 := by
            field_simp
        _ ≤ (b : ℝ) * Real.log 2 := h4
    rw [Real.logb, le_div_iff₀ (by positivity)]
    rw [show A * (2 * (Real.log b / Real.log 2)) = 2 * A * Real.log b / Real.log 2 by ring,
      div_le_iff₀ hlog2]
    linarith
  · intro a h ha hh
    -- `m ≥ M/b^A - 1`
    have hm := Thm12.m_ge lam A hlam hlamA b a hb1 ha
    set m : ℕ := mOf lam b a with hmdef
    have hmnn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hhr : 4 * (h : ℝ) ≤ m := by exact_mod_cast hh
    have hpS : (m : ℝ) / 2 ≤ pStar lam b a h := by
      unfold pStar
      rw [← hmdef]
      linarith
    -- `M / b^A ≥ 4(√2+Δ)√M + 2(2K₀+1) + 1`
    have hbig : (4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) * (b : ℝ) ^ A ≤
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ)) := hN2 b hbN2
    have hsq : Real.sqrt ((2 : ℝ) ^ b) = (2 : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_mul zero_le_two]
      ring_nf
    have hMdiv : 4 * (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) + 2 * (2 * K0 + 1) *
        Real.sqrt ((2 : ℝ) ^ b) ≤ (2 : ℝ) ^ b / (b : ℝ) ^ A := by
      have hs1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ b) := by
        rw [hsq]
        exact Real.one_le_rpow one_le_two (by positivity)
      have hsplit : (4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) * Real.sqrt ((2 : ℝ) ^ b) ≤
          (2 : ℝ) ^ b / (b : ℝ) ^ A := by
        rw [le_div_iff₀ hbA]
        have h1 : (4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) * Real.sqrt ((2 : ℝ) ^ b) *
            (b : ℝ) ^ A =
            ((4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) * (b : ℝ) ^ A) *
              Real.sqrt ((2 : ℝ) ^ b) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg ((2 : ℝ) ^ b))
        refine h2.trans (le_of_eq ?_)
        rw [hsq, ← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ) b]
        congr 1
        ring
      calc 4 * (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) + 2 * (2 * K0 + 1) *
            Real.sqrt ((2 : ℝ) ^ b)
          = (4 * (Real.sqrt 2 + Δ) + 2 * (2 * K0 + 1)) * Real.sqrt ((2 : ℝ) ^ b) := by ring
        _ ≤ _ := hsplit
    have hs1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ b) := by
      rw [hsq]
      exact Real.one_le_rpow one_le_two (by positivity)
    have hsnn : (0 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ b) := Real.sqrt_nonneg _
    have hDnn : (0 : ℝ) ≤ Real.sqrt 2 + Δ := by positivity
    -- `m ≥ 2(√2+Δ)√M` and `m ≥ 2(2K₀+1)`
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hmbig : 2 * (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) + 2 * (2 * K0 + 1) ≤ (m : ℝ) := by
      have h1 : 2 * (2 * K0 + 1) ≤ 2 * (2 * K0 + 1) * Real.sqrt ((2 : ℝ) ^ b) := by
        nlinarith
      have h2 : 2 * (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) ≤
          4 * (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) - 1 := by
        nlinarith
      linarith
    constructor
    · -- `ProbeOK`
      unfold ProbeOK
      refine max_le ?_ ?_
      · have h2 : (b : ℝ) ^ (-(lam / 40)) ≤ 1 / 2 := by
          have h := hN1 b hbN1
          rw [Real.rpow_neg hbr0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hbr0 _) (by norm_num)]
          linarith
        have h3 : (m : ℝ) * (b : ℝ) ^ (-(lam / 40)) ≤ (m : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left h2 hmnn
        rw [← hmdef]
        linarith
      · linarith
    · -- `2^(-c p_*) ≤ ε`
      have hpK : K0 ≤ pStar lam b a h := by
        have : 2 * (2 * K0 + 1) ≤ (m : ℝ) := by nlinarith
        linarith
      have hmono : (2 : ℝ) ^ (-(c * pStar lam b a h)) ≤ (2 : ℝ) ^ (-(c * K0)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      refine hmono.trans ?_
      have hle : -(c * K0) ≤ Real.logb 2 ε := by
        have h1 : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by
          rw [one_div, Real.logb_inv]
        have h2 : -Real.logb 2 ε ≤ |Real.logb 2 (1 / ε)| := by
          rw [← h1]; exact le_abs_self _
        have h3 : c * K0 = |Real.logb 2 (1 / ε)| := by
          rw [hK0]; field_simp
        rw [h3]
        linarith
      calc (2 : ℝ) ^ (-(c * K0)) ≤ (2 : ℝ) ^ Real.logb 2 ε :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hle
        _ = ε := Real.rpow_logb two_pos (by norm_num) hε

end

end SelectiveLookup
