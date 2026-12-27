module

public import Thm12_Act

/-!
# Theorem 12: the separation parameter

`Thm12.tauf` is the separation bound of a pair `(m, t)` of parameters,
`Thm12.sFn` the rank threshold of a dimension, and `Thm12.tauf_bound` is the
hypothesis `hτs` of `Thm12.Data.net_of_data'`: once the dimension is at least
`(1 - ε)(m - t)` the rank threshold exceeds `4 c (m - t)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

/-- The kernel-dimension threshold. -/
def kcut (Δ : ℝ) (b : ℕ) : ℕ := ⌈(Real.sqrt 2 + Δ / 2) * Real.sqrt (2 ^ b)⌉₊

/-- The kernel-dimension threshold of a dimension. -/
def kk (Δ : ℝ) (b d : ℕ) : ℕ := max ((d + 1) / 2) (kcut Δ b)

/-- The rank threshold of a dimension. -/
def sFn (Δ : ℝ) (b d : ℕ) : ℕ := d - kk Δ b d

theorem sFn_le (Δ : ℝ) (b d : ℕ) : sFn Δ b d ≤ d := Nat.sub_le _ _

/-- The exponent constant of the separation bound. -/
def cc (Δ : ℝ) : ℝ := Δ / (16 * (Real.sqrt 2 + Δ))

/-- The codimension budget allowed by the separation bound. -/
def epsOf (Δ : ℝ) : ℝ := Δ / (8 * (Real.sqrt 2 + Δ))

/-- The parameters at which the separation bound is nontrivial. -/
def TauOK (Δ : ℝ) (b : ℕ) (rm m t : ℕ) : Prop :=
  (Real.sqrt 2 + Δ) * Real.sqrt (2 ^ b) ≤ (m : ℝ) - t ∧
    (rm : ℝ) ≤ epsOf Δ * ((m : ℝ) - t)

/-- The separation bound of a pair of parameters. -/
def tauf (Δ : ℝ) (b : ℕ) (rf : ℕ → ℕ) (m t : ℕ) : ℝ :=
  if TauOK Δ b (rf m) m t then (2 : ℝ) ^ (-(cc Δ * ((m : ℝ) - t))) else 1

theorem tauf_nonneg (Δ : ℝ) (b : ℕ) (rf : ℕ → ℕ) (m t : ℕ) : 0 ≤ tauf Δ b rf m t := by
  unfold tauf
  split
  · positivity
  · norm_num

theorem sqrt2_pos : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem cc_pos (Δ : ℝ) (hΔ : 0 < Δ) : 0 < cc Δ := by
  unfold cc
  have := sqrt2_pos
  positivity

theorem cc_le (Δ : ℝ) (hΔ : 0 < Δ) : cc Δ ≤ 1 / 16 := by
  unfold cc
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := sqrt2_pos
  nlinarith

theorem epsOf_le (Δ : ℝ) (hΔ : 0 < Δ) : epsOf Δ ≤ 1 / 8 := by
  unfold epsOf
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := sqrt2_pos
  nlinarith

theorem epsOf_nonneg (Δ : ℝ) (hΔ : 0 < Δ) : 0 ≤ epsOf Δ := by
  unfold epsOf
  have := sqrt2_pos
  positivity

/-- The separation bound grows with the number of probed gates. -/
theorem tauf_mono (Δ : ℝ) (b : ℕ) (rf : ℕ → ℕ) (hΔ : 0 < Δ) (m g g' : ℕ) (h : g ≤ g') :
    tauf Δ b rf m g ≤ tauf Δ b rf m g' := by
  have hg : ((g : ℝ)) ≤ (g' : ℝ) := by exact_mod_cast h
  have hmono : TauOK Δ b (rf m) m g' → TauOK Δ b (rf m) m g := by
    rintro ⟨h1, h2⟩
    refine ⟨by linarith, le_trans h2 ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (epsOf_nonneg Δ hΔ)
  unfold tauf
  by_cases hb' : TauOK Δ b (rf m) m g'
  · simp only [hb', hmono hb', ↓reduceIte]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hcc := (cc_pos Δ hΔ).le
    have : cc Δ * ((m : ℝ) - g') ≤ cc Δ * ((m : ℝ) - g) :=
      mul_le_mul_of_nonneg_left (by linarith) hcc
    linarith
  · simp only [hb', ↓reduceIte]
    by_cases hbg : TauOK Δ b (rf m) m g
    · simp only [hbg, ↓reduceIte]
      have hp : 0 ≤ (m : ℝ) - g := by
        have h1 := hbg.1
        have h2 : 0 ≤ (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) := by
          have := sqrt2_pos
          positivity
        linarith
      have : (2 : ℝ) ^ (-(cc Δ * ((m : ℝ) - g))) ≤ (2 : ℝ) ^ (0 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := (cc_pos Δ hΔ).le
        nlinarith
      rwa [Real.rpow_zero] at this
    · simp only [hbg, ↓reduceIte]
      exact le_refl 1

/-- **The rank threshold beats the separation exponent.** -/
theorem tauf_bound (Δ : ℝ) (b : ℕ) (rf : ℕ → ℕ) (hΔ : 0 < Δ)
    (hbig : 16 / Δ ≤ Real.sqrt ((2 : ℝ) ^ b)) (m t d : ℕ)
    (hd : m ≤ t + rf m + d) :
    (1 / 2 ^ sFn Δ b d : ℝ) ≤ tauf Δ b rf m t ^ 4 := by
  have hs2 := sqrt2_pos
  have hsq : 0 ≤ Real.sqrt ((2 : ℝ) ^ b) := Real.sqrt_nonneg _
  unfold tauf
  by_cases hok : TauOK Δ b (rf m) m t
  · simp only [hok, ↓reduceIte]
    obtain ⟨h1, h2⟩ := hok
    set p : ℝ := (m : ℝ) - t with hp
    have hp0 : 0 ≤ p := by nlinarith
    have hpM : (Real.sqrt 2 + Δ) * Real.sqrt ((2 : ℝ) ^ b) ≤ p := h1
    have hMp : Real.sqrt ((2 : ℝ) ^ b) ≤ p / (Real.sqrt 2 + Δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hpM]
    have hpbig : 16 * (Real.sqrt 2 + Δ) / Δ ≤ p := by
      have h3 : 16 / Δ * (Real.sqrt 2 + Δ) ≤ Real.sqrt ((2 : ℝ) ^ b) * (Real.sqrt 2 + Δ) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      have h4 : 16 * (Real.sqrt 2 + Δ) / Δ = 16 / Δ * (Real.sqrt 2 + Δ) := by ring
      rw [h4]
      nlinarith
    -- the dimension is large
    have hdge : (1 - epsOf Δ) * p - 1 ≤ (d : ℝ) := by
      have h5 : (m : ℝ) ≤ (t : ℝ) + (rf m : ℝ) + (d : ℝ) := by exact_mod_cast hd
      have h6 : p - (rf m : ℝ) ≤ (d : ℝ) := by rw [hp]; linarith
      have h7 : (rf m : ℝ) ≤ epsOf Δ * p := h2
      nlinarith
    -- the rank threshold
    have hkey : 4 * (cc Δ * p) ≤ (sFn Δ b d : ℝ) := by
      rcases le_or_gt (kcut Δ b) ((d + 1) / 2) with hcase | hcase
      · -- the halving threshold
        have hkk : kk Δ b d = (d + 1) / 2 := max_eq_left hcase
        have hsf : sFn Δ b d = d - (d + 1) / 2 := by rw [sFn, hkk]
        have hsf2 : 2 * (d - (d + 1) / 2) + 1 ≥ d := by omega
        have hsfr : (d : ℝ) - 1 ≤ 2 * (sFn Δ b d : ℝ) := by
          rw [hsf]
          have : (d : ℕ) ≤ 2 * (d - (d + 1) / 2) + 1 := hsf2
          have h8 : ((d : ℕ) : ℝ) ≤ ((2 * (d - (d + 1) / 2) + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at h8
          linarith
        have hceps := epsOf_le Δ hΔ
        have hcc := cc_le Δ hΔ
        have hccp : cc Δ * p ≤ p / 16 := by
          have := mul_le_mul_of_nonneg_right hcc hp0
          linarith
        have hdr : (1 - epsOf Δ) * p - 1 ≤ (d : ℝ) := hdge
        have h9 : (7 / 8 : ℝ) * p - 1 ≤ (d : ℝ) := by nlinarith [epsOf_nonneg Δ hΔ]
        have hp4 : (8 : ℝ) ≤ p := by
          have h17 : (16 : ℝ) * (Real.sqrt 2 + Δ) / Δ ≥ 8 := by
            rw [ge_iff_le, le_div_iff₀ hΔ]
            nlinarith
          linarith
        nlinarith
      · -- the square-root threshold
        have hkk : kk Δ b d = kcut Δ b := max_eq_right hcase.le
        have hsf : sFn Δ b d = d - kcut Δ b := by rw [sFn, hkk]
        have hcut : (kcut Δ b : ℝ) ≤ (Real.sqrt 2 + Δ / 2) * Real.sqrt ((2 : ℝ) ^ b) + 1 := by
          unfold kcut
          have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (Real.sqrt 2 + Δ / 2) *
            Real.sqrt ((2 : ℝ) ^ b) by positivity)
          linarith
        have hcut2 : (kcut Δ b : ℝ) ≤ (1 - Δ / (2 * (Real.sqrt 2 + Δ))) * p + 1 := by
          have h10 : (Real.sqrt 2 + Δ / 2) * Real.sqrt ((2 : ℝ) ^ b) ≤
              (Real.sqrt 2 + Δ / 2) * (p / (Real.sqrt 2 + Δ)) :=
            mul_le_mul_of_nonneg_left hMp (by positivity)
          have h11 : (Real.sqrt 2 + Δ / 2) * (p / (Real.sqrt 2 + Δ)) =
              (1 - Δ / (2 * (Real.sqrt 2 + Δ))) * p := by
            field_simp
            ring
          linarith [h10, h11.le, h11.ge]
        have hsfr : (d : ℝ) - (kcut Δ b : ℝ) ≤ (sFn Δ b d : ℝ) := by
          rw [hsf]
          rcases le_or_gt (kcut Δ b) d with hle | hgt
          · rw [Nat.cast_sub hle]
          · have : (d : ℝ) - (kcut Δ b : ℝ) ≤ 0 := by
              have : (d : ℝ) ≤ (kcut Δ b : ℝ) := by exact_mod_cast hgt.le
              linarith
            have h12 : (0 : ℝ) ≤ ((d - kcut Δ b : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
        -- combine
        have hA : Δ / (2 * (Real.sqrt 2 + Δ)) - epsOf Δ = 3 * Δ / (8 * (Real.sqrt 2 + Δ)) := by
          unfold epsOf
          field_simp
          ring
        have hB : 4 * cc Δ = 2 * Δ / (8 * (Real.sqrt 2 + Δ)) := by
          unfold cc
          field_simp
          ring
        have hmargin : Δ / (8 * (Real.sqrt 2 + Δ)) * p ≥ 2 := by
          rw [ge_iff_le, ← div_le_iff₀' (by positivity)]
          have h16 : 2 / (Δ / (8 * (Real.sqrt 2 + Δ))) = 16 * (Real.sqrt 2 + Δ) / Δ := by
            field_simp
            ring
          rw [h16]
          exact hpbig
        have hstep : 4 * (cc Δ * p) + 2 ≤ (1 - epsOf Δ) * p -
            (1 - Δ / (2 * (Real.sqrt 2 + Δ))) * p := by
          have hexp : (1 - epsOf Δ) * p - (1 - Δ / (2 * (Real.sqrt 2 + Δ))) * p =
              (Δ / (2 * (Real.sqrt 2 + Δ)) - epsOf Δ) * p := by ring
          rw [hexp, hA]
          have h13 : 4 * (cc Δ * p) = 2 * Δ / (8 * (Real.sqrt 2 + Δ)) * p := by
            rw [show 4 * (cc Δ * p) = (4 * cc Δ) * p by ring, hB]
          rw [h13]
          have h14 : 3 * Δ / (8 * (Real.sqrt 2 + Δ)) * p -
              2 * Δ / (8 * (Real.sqrt 2 + Δ)) * p = Δ / (8 * (Real.sqrt 2 + Δ)) * p := by
            ring
          linarith [hmargin, h14.le, h14.ge]
        linarith
    -- conclude
    have hpow : ((2 : ℝ) ^ (-(cc Δ * p))) ^ 4 = (2 : ℝ) ^ (-(4 * (cc Δ * p))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(cc Δ * p))) 4, ← Real.rpow_mul zero_le_two]
      congr 1
      push_cast
      ring
    rw [hpow]
    have h15 : (1 / 2 ^ sFn Δ b d : ℝ) = (2 : ℝ) ^ (-(sFn Δ b d : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    rw [h15]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · simp only [hok, ↓reduceIte, one_pow]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)

end Thm12

end

end SelectiveLookup
