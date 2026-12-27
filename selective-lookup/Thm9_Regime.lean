module

public import Thm9_Lower
public import Thm9_Upper
public import Thm8_Regime

/-!
# Theorem 9: the regime bookkeeping

`Thm9_Upper` and `Thm9_Lower` are matched against the paper's statement
`log C_*(t,r,q) = -1/2 max(0, a Λ_q - r) + O(B)` in the regime `c₀ M/b ≤ B ≤ C₀ M/b`.
The bridge is the identity `D = 4 max(B,q)/B`, which turns `log₂(b/D)` into
`Λ_q + O(1)` whenever `D ≤ b`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Elementary facts about `Cstar9` -/

theorem Cstar9_le_one (b B t r q : ℕ) : Cstar9 b B t r q ≤ 1 :=
  Cstar9_le (by rintro c ⟨T, enc, dec, -, rfl⟩; exact corr9_le_one enc dec)

theorem Cstar9_pos {b B t r q : ℕ} (ht : t ≤ B * b) : 0 < Cstar9 b B t r q :=
  lt_of_lt_of_le (Cstar_pos (b := b) (B := B) (t := t) (r := (r : ℝ))
    (by positivity) ht) (Cstar_le_Cstar9 b B t r q)

theorem logb_Cstar9_nonpos {b B t r q : ℕ} (ht : t ≤ B * b) :
    Real.logb 2 (Cstar9 b B t r q) ≤ 0 := by
  calc Real.logb 2 (Cstar9 b B t r q) ≤ Real.logb 2 1 :=
        Real.logb_le_logb_of_le (by norm_num) (Cstar9_pos ht) (Cstar9_le_one b B t r q)
    _ = 0 := Real.logb_one

/-! ### `Λ_q` and `D` -/

theorem Lam_nonneg (b B q : ℕ) : 0 ≤ Lam b B q := le_max_left _ _

theorem Dval_eq {B : ℕ} (q : ℕ) (hB : 1 ≤ B) :
    Dval B q = 4 * max (B : ℝ) (q : ℝ) / B := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [Dval]
  rcases le_total (q : ℝ) (B : ℝ) with h | h
  · rw [max_eq_left h, max_eq_left (by rw [div_le_one hBR]; exact h)]
    field_simp
  · rw [max_eq_right h, max_eq_right (by rw [le_div_iff₀ hBR]; linarith)]
    field_simp

theorem Dval_pos' {B : ℕ} (q : ℕ) (hB : 1 ≤ B) : 0 < Dval B q := by
  rw [Dval]
  have : (0 : ℝ) ≤ (q : ℝ) / B := by positivity
  have h1 : (1 : ℝ) ≤ max 1 ((q : ℝ) / B) := le_max_left _ _
  linarith

theorem logb_Dval {B : ℕ} (q : ℕ) (hB : 1 ≤ B) :
    Real.logb 2 (Dval B q)
      = 2 + Real.logb 2 (max (B : ℝ) (q : ℝ)) - Real.logb 2 B := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hmax : (0 : ℝ) < max (B : ℝ) (q : ℝ) := lt_of_lt_of_le hBR (le_max_left _ _)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;>
      norm_num
  rw [Dval_eq q hB, Real.logb_div (by positivity) (ne_of_gt hBR), Real.logb_mul (by norm_num)
    (ne_of_gt hmax), h4]

theorem logb_regime_low {c₀ : ℝ} (hc₀ : 0 < c₀) {b B : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) :
    (b : ℝ) - lval b - Real.logb 2 B ≤ -(Real.logb 2 c₀) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpos : (0 : ℝ) < c₀ * 2 ^ b / b := by positivity
  have hmono : Real.logb 2 (c₀ * 2 ^ b / b) ≤ Real.logb 2 B :=
    Real.logb_le_logb_of_le (by norm_num) hpos hlow
  have hval : Real.logb 2 (c₀ * 2 ^ b / b) = Real.logb 2 c₀ + (b : ℝ) - lval b := by
    rw [Real.logb_div (by positivity) (ne_of_gt hbR), Real.logb_mul (ne_of_gt hc₀)
      (by positivity), lval]
    have : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
    rw [this]
  rw [hval] at hmono
  linarith

theorem Lam_le_lval {c₀ : ℝ} (hc₀ : 0 < c₀) {b B q : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) :
    Lam b B q ≤ lval b + max 0 (-(Real.logb 2 c₀)) := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hlv : 0 ≤ lval b := Real.logb_nonneg (by norm_num) hbR
  have hc : 0 ≤ max 0 (-(Real.logb 2 c₀)) := le_max_left _ _
  have hreg := logb_regime_low hc₀ hb hB hlow
  have hmax : Real.logb 2 (B : ℝ) ≤ Real.logb 2 (max (B : ℝ) (q : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) hBR (le_max_left _ _)
  have hX : Real.logb 2 ((2 : ℝ) ^ b / max (B : ℝ) (q : ℝ))
      ≤ lval b + max 0 (-(Real.logb 2 c₀)) := by
    have hmaxpos : (0 : ℝ) < max (B : ℝ) (q : ℝ) := lt_of_lt_of_le hBR (le_max_left _ _)
    have hsplit : Real.logb 2 ((2 : ℝ) ^ b / max (B : ℝ) (q : ℝ))
        = (b : ℝ) - Real.logb 2 (max (B : ℝ) (q : ℝ)) := by
      rw [Real.logb_div (by positivity) (ne_of_gt hmaxpos)]
      have : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
      rw [this]
    rw [hsplit]
    have hle : -(Real.logb 2 c₀) ≤ max 0 (-(Real.logb 2 c₀)) := le_max_right _ _
    linarith
  exact max_le (by linarith) hX

theorem lval_le_Lam {C₀ : ℝ} (hC₀ : 0 < C₀) {b B q : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b) (hq : q ≤ B) :
    lval b - Real.logb 2 C₀ ≤ Lam b B q := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hqB : (q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq
  have hmaxeq : max (B : ℝ) (q : ℝ) = (B : ℝ) := max_eq_left hqB
  have hmono : Real.logb 2 (B : ℝ) ≤ Real.logb 2 (C₀ * 2 ^ b / b) :=
    Real.logb_le_logb_of_le (by norm_num) hBR hhigh
  have hval : Real.logb 2 (C₀ * 2 ^ b / b) = Real.logb 2 C₀ + (b : ℝ) - lval b := by
    rw [Real.logb_div (by positivity) (ne_of_gt hbR), Real.logb_mul (ne_of_gt hC₀)
      (by positivity), lval]
    have : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
    rw [this]
  rw [hval] at hmono
  have hsplit : Real.logb 2 ((2 : ℝ) ^ b / max (B : ℝ) (q : ℝ))
      = (b : ℝ) - Real.logb 2 (B : ℝ) := by
    rw [hmaxeq, Real.logb_div (by positivity) (ne_of_gt hBR)]
    have : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
    rw [this]
  refine le_trans ?_ (le_max_right 0 _)
  rw [hsplit]
  linarith

theorem Lam_le_logb_ratio {c₀ : ℝ} (hc₀ : 0 < c₀) {b B q : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hD : Dval B q ≤ (b : ℝ)) :
    Lam b B q ≤ Real.logb 2 ((b : ℝ) / Dval B q) + (2 + max 0 (-(Real.logb 2 c₀))) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hDpos : 0 < Dval B q := Dval_pos' q hB
  have hc : 0 ≤ max 0 (-(Real.logb 2 c₀)) := le_max_left _ _
  have hratio : 0 ≤ Real.logb 2 ((b : ℝ) / Dval B q) := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hDpos]
    linarith
  have hsplit : Real.logb 2 ((b : ℝ) / Dval B q) = lval b - Real.logb 2 (Dval B q) := by
    rw [Real.logb_div (ne_of_gt hbR) (ne_of_gt hDpos), lval]
  have hreg := logb_regime_low hc₀ hb hB hlow
  have hle : -(Real.logb 2 c₀) ≤ max 0 (-(Real.logb 2 c₀)) := le_max_right _ _
  refine max_le (by linarith) ?_
  have hmaxpos : (0 : ℝ) < max (B : ℝ) (q : ℝ) := lt_of_lt_of_le hBR (le_max_left _ _)
  have hX : Real.logb 2 ((2 : ℝ) ^ b / max (B : ℝ) (q : ℝ))
      = (b : ℝ) - Real.logb 2 (max (B : ℝ) (q : ℝ)) := by
    rw [Real.logb_div (by positivity) (ne_of_gt hmaxpos)]
    have : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
    rw [this]
  rw [hX, hsplit, logb_Dval q hB]
  linarith


/-! ### The upper side -/

/-- The constant of the upper estimate. -/
def KU (c₀ C₀ : ℝ) : ℝ :=
  (Real.logb 2 (bthr c₀ C₀) + max 0 (-(Real.logb 2 c₀)))
    + ((2 + max 0 (-(Real.logb 2 c₀))) / 2 + 2 * (14 + Real.log (1 + 3 * C₀)))
    + max 0 (Real.logb 2 (4 / c₀)) / 2

set_option maxHeartbeats 1000000 in
theorem upper9 {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {b B t r q : ℕ}
    (hb1 : 1 ≤ b) (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b)
    (ht : t ≤ B * b) :
    Real.logb 2 (Cstar9 b B t r q) + max 0 (aval b B t * Lam b B q - r) / 2
      ≤ KU c₀ C₀ * B := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hbR1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hBpos; simp at hBpos
    · exact h
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBpos
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have havn : 0 ≤ aval b B t := aval_nonneg hb1 ht
  have havB : aval b B t ≤ (B : ℝ) := aval_le
  have hnp := logb_Cstar9_nonpos (b := b) (B := B) (t := t) (r := r) (q := q) ht
  have hLamnn := Lam_nonneg b B q
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hl2ne : Real.log 2 ≠ 0 := ne_of_gt hl2pos
  set Dc : ℝ := max 0 (-(Real.logb 2 c₀)) with hDcdef
  have hDcnn : 0 ≤ Dc := le_max_left _ _
  set CC : ℝ := 14 + Real.log (1 + 3 * C₀) with hCCdef
  have hCCpos : 0 < CC := by
    have : 0 < Real.log (1 + 3 * C₀) := Real.log_pos (by linarith)
    rw [hCCdef]; linarith
  set c3 : ℝ := max 0 (Real.logb 2 (4 / c₀)) with hc3def
  have hc3nn : 0 ≤ c3 := le_max_left _ _
  have hbthrnn : 0 ≤ Real.logb 2 (bthr c₀ C₀) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have : 1 ≤ bthr c₀ C₀ := by rw [bthr]; omega
    exact_mod_cast this
  have hKU1 : Real.logb 2 (bthr c₀ C₀) + Dc ≤ KU c₀ C₀ := by
    rw [KU, ← hDcdef, ← hCCdef, ← hc3def]
    linarith
  have hKU2 : (2 + Dc) / 2 + 2 * CC ≤ KU c₀ C₀ := by
    rw [KU, ← hDcdef, ← hCCdef, ← hc3def]
    linarith
  have hKU3 : c3 / 2 ≤ KU c₀ C₀ := by
    rw [KU, ← hDcdef, ← hCCdef, ← hc3def]
    linarith
  rcases lt_or_ge b (bthr c₀ C₀) with hsmall | hlarge
  · -- small `b`: the whole correction term is `O(B)`
    have hlv : lval b ≤ Real.logb 2 (bthr c₀ C₀) := by
      rw [lval]
      exact Real.logb_le_logb_of_le (by norm_num) hbR (by exact_mod_cast hsmall.le)
    have hLam : Lam b B q ≤ Real.logb 2 (bthr c₀ C₀) + Dc := by
      refine le_trans (Lam_le_lval hc₀ hb1 hB1 hlow) ?_
      rw [hDcdef]
      linarith
    have hprod : aval b B t * Lam b B q ≤ (B : ℝ) * (Real.logb 2 (bthr c₀ C₀) + Dc) :=
      mul_le_mul havB hLam hLamnn hBnn
    have hnn : (0 : ℝ) ≤ (B : ℝ) * (Real.logb 2 (bthr c₀ C₀) + Dc) :=
      mul_nonneg hBnn (by linarith)
    have hmax : max 0 (aval b B t * Lam b B q - r)
        ≤ (B : ℝ) * (Real.logb 2 (bthr c₀ C₀) + Dc) := max_le hnn (by linarith)
    have hmul : (B : ℝ) * (Real.logb 2 (bthr c₀ C₀) + Dc) ≤ (B : ℝ) * KU c₀ C₀ :=
      mul_le_mul_of_nonneg_left hKU1 hBnn
    linarith
  · -- large `b`
    have hb4 : 4 ≤ b := by rw [bthr] at hlarge; omega
    have hb25 : 25000 ≤ b := by rw [bthr] at hlarge; omega
    have hbc : ⌈100 / c₀⌉₊ ≤ b := by rw [bthr] at hlarge; omega
    have hbB : b ≤ B := b_le_B hc₀ hb1 hbc hlow
    have hreg : (B : ℝ) * b ≤ C₀ * 2 ^ b := by
      rw [le_div_iff₀ hbR] at hhigh
      linarith
    have hKUnn : (0 : ℝ) ≤ KU c₀ C₀ := le_trans (by linarith) hKU3
    rcases le_or_gt (Dval B q) (b : ℝ) with hDle | hDgt
    · rcases le_or_gt (aval b B t * Lam b B q - r) 0 with hc | hc
      · rw [max_eq_left hc]
        have hz : (0 : ℝ) ≤ KU c₀ C₀ * B := mul_nonneg hKUnn hBnn
        linarith
      · -- the real case: the optimisation of `Thm9_Upper`
        have hup := Cstar9_le_upper (b := b) (B := B) (t := t) (r := r) (q := q) hC₀
          hb4 hB1 ht hbB (regime_hell hb25) (regime_hpw hb25) (regime_hln hbB hB1) hDle hreg
        have hpos := Cstar9_pos (b := b) (B := B) (t := t) (r := r) (q := q) ht
        have hE : Real.logb 2 (Real.exp (((r : ℝ) * Real.log 2
              - aval b B t * Real.log ((b : ℝ) / Dval B q)) / 2 + CC * (B : ℝ)))
            = ((r : ℝ) - aval b B t * Real.logb 2 ((b : ℝ) / Dval B q)) / 2
              + CC * (B : ℝ) / Real.log 2 := by
          rw [Real.logb, Real.log_exp, Real.logb]
          field_simp
        have hlogb : Real.logb 2 (Cstar9 b B t r q)
            ≤ ((r : ℝ) - aval b B t * Real.logb 2 ((b : ℝ) / Dval B q)) / 2
              + CC * (B : ℝ) / Real.log 2 := by
          rw [← hE]
          exact Real.logb_le_logb_of_le (by norm_num) hpos hup
        have hCCB : CC * (B : ℝ) / Real.log 2 ≤ 2 * CC * B := by
          rw [div_le_iff₀ hl2pos]
          nlinarith [hCCpos, hBnn, hl2, mul_nonneg hCCpos.le hBnn]
        have hLamr := Lam_le_logb_ratio hc₀ hb1 hB1 hlow hDle
        have hprod : aval b B t * Lam b B q
            ≤ aval b B t * Real.logb 2 ((b : ℝ) / Dval B q) + (B : ℝ) * (2 + Dc) := by
          have h1 : aval b B t * Lam b B q
              ≤ aval b B t * (Real.logb 2 ((b : ℝ) / Dval B q) + (2 + Dc)) := by
            refine mul_le_mul_of_nonneg_left ?_ havn
            rw [hDcdef]
            exact hLamr
          have h2 : aval b B t * (2 + Dc) ≤ (B : ℝ) * (2 + Dc) :=
            mul_le_mul_of_nonneg_right havB (by linarith)
          nlinarith [h1, h2]
        rw [max_eq_right hc.le]
        have hmul : (B : ℝ) * ((2 + Dc) / 2 + 2 * CC) ≤ (B : ℝ) * KU c₀ C₀ :=
          mul_le_mul_of_nonneg_left hKU2 hBnn
        linarith
    · -- `D > b`: the balance assumption forces `Λ = O(1)`
      have hmaxpos : (0 : ℝ) < max (B : ℝ) (q : ℝ) := lt_of_lt_of_le hBpos (le_max_left _ _)
      have hbig : c₀ * 2 ^ b / 4 < max (B : ℝ) (q : ℝ) := by
        rw [Dval_eq q hB1, lt_div_iff₀ hBpos] at hDgt
        rw [div_le_iff₀ hbR] at hlow
        linarith
      have hlt : (2 : ℝ) ^ b / max (B : ℝ) (q : ℝ) < 4 / c₀ := by
        rw [div_lt_div_iff₀ hmaxpos hc₀]
        linarith
      have hLam : Lam b B q ≤ c3 := by
        refine max_le hc3nn ?_
        refine le_trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt.le) ?_
        rw [hc3def]
        exact le_max_right _ _
      have hprod : aval b B t * Lam b B q ≤ (B : ℝ) * c3 :=
        mul_le_mul havB hLam hLamnn hBnn
      have hnn : (0 : ℝ) ≤ (B : ℝ) * c3 := mul_nonneg hBnn hc3nn
      have hmax : max 0 (aval b B t * Lam b B q - r) ≤ (B : ℝ) * c3 :=
        max_le hnn (by linarith)
      have hmul : (B : ℝ) * (c3 / 2) ≤ (B : ℝ) * KU c₀ C₀ :=
        mul_le_mul_of_nonneg_left hKU3 hBnn
      linarith


/-! ### The lower side: small arithmetic helpers -/

theorem max_shift_le (x F : ℝ) (hF : 0 ≤ F) : max 0 (x + F) ≤ max 0 x + F :=
  max_le (by linarith [le_max_left (0 : ℝ) x]) (by linarith [le_max_right (0 : ℝ) x])

theorem lval_le_two_mul {b : ℕ} (hb : 1 ≤ b) : lval b ≤ 2 * (b : ℝ) := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have h1 : Real.log b ≤ (b : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [lval, Real.logb, div_le_iff₀ hl2pos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ))
    (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)]

theorem logb_two_twelve_le : Real.logb 2 12 ≤ 4 := by
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.logb, div_le_iff₀ hl2pos]
  linarith

/-- A natural division is at least half of the true quotient, once it is at least one. -/
theorem nat_div_two_mul {x n : ℕ} (hn : 1 ≤ n) (h : 1 ≤ x / n) :
    (x : ℝ) < 2 * n * ((x / n : ℕ) : ℝ) := by
  have h1 : ((n : ℝ)) * ((x / n : ℕ) : ℝ) + ((x % n : ℕ) : ℝ) = (x : ℝ) := by
    exact_mod_cast Nat.div_add_mod x n
  have h2 : ((x % n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.mod_lt _ hn
  have h3 : (n : ℝ) ≤ (n : ℝ) * ((x / n : ℕ) : ℝ) :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast h)
  linarith

/-- Transfer of a Theorem 8 lower bound through `Cstar ≤ Cstar9`. -/
theorem transfer9 {b B t r q : ℕ} {E F : ℝ} (ht : t ≤ B * b) (hF : 0 ≤ F)
    (h8 : -E ≤ Real.logb 2 (Cstar b B t (r : ℝ)) + max 0 (aval b B t * lval b - r) / 2)
    (hcmp : aval b B t * lval b ≤ aval b B t * Lam b B q + F) :
    -(E + F / 2) ≤ Real.logb 2 (Cstar9 b B t r q)
      + max 0 (aval b B t * Lam b B q - r) / 2 := by
  have hpos : 0 < Cstar b B t (r : ℝ) := Cstar_pos (by positivity) ht
  have hmono : Real.logb 2 (Cstar b B t (r : ℝ)) ≤ Real.logb 2 (Cstar9 b B t r q) :=
    Real.logb_le_logb_of_le (by norm_num) hpos (Cstar_le_Cstar9 b B t r q)
  have h1 : max 0 (aval b B t * lval b - r)
      ≤ max 0 (aval b B t * Lam b B q - r) + F :=
    le_trans (max_le_max le_rfl (by linarith)) (max_shift_le _ F hF)
  linarith


/-! ### The number of candidate class sets -/

theorem choose_le_pow_aux {n A W rr : ℕ} (hn : 1 ≤ n) (hnW : n ≤ W)
    (hW : W ≤ n * A / 3) (hA : A ^ n ≤ 2 ^ rr) : W.choose n ≤ 2 ^ rr := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hWle : (W : ℝ) ≤ (n : ℝ) * A / 3 := by
    calc (W : ℝ) ≤ ((n * A / 3 : ℕ) : ℝ) := by exact_mod_cast hW
      _ ≤ ((n * A : ℕ) : ℝ) / 3 := Nat.cast_div_le
      _ = (n : ℝ) * A / 3 := by push_cast; ring
  have hratio : (W : ℝ) / n ≤ (A : ℝ) / 3 := by
    rw [div_le_iff₀ hnR]; linarith
  have hchoose : ((W.choose n : ℕ) : ℝ) ≤ ((W : ℝ) / n) ^ n * Real.exp n := by
    refine le_trans ?_ (sum_choose_le hn hnW)
    have hmem : n ∈ range (n + 1) := by simp
    have hsum := Finset.single_le_sum (f := fun j => W.choose j) (fun i _ => Nat.zero_le _) hmem
    exact_mod_cast hsum
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul]; norm_num
  have hkey : ((A : ℝ) / 3) ^ n * Real.exp n ≤ (A : ℝ) ^ n := by
    have h2 : (Real.exp 1) ^ n ≤ (3 : ℝ) ^ n :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) n
    have h4 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hA0 : (0 : ℝ) ≤ (A : ℝ) ^ n := by positivity
    rw [hexp, div_pow, div_mul_eq_mul_div, div_le_iff₀ h4]
    nlinarith [h2, hA0]
  have hmid : ((W : ℝ) / n) ^ n * Real.exp n ≤ ((A : ℝ) / 3) ^ n * Real.exp n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio n) (Real.exp_nonneg _)
  have hAn : ((A : ℝ)) ^ n ≤ (2 : ℝ) ^ rr := by exact_mod_cast hA
  have hcast : ((W.choose n : ℕ) : ℝ) ≤ ((2 : ℝ)) ^ rr := by linarith
  exact_mod_cast hcast

theorem Jcl_eq (b B t r : ℕ) (hn : 1 ≤ n0 b B t) :
    Jcl b B t r = max (n0 b B t) (min (2 ^ b) (n0 b B t * Acl b B t r / 3)) := by
  rw [Jcl, max_eq_right]
  exact le_trans hn (le_max_left _ _)

theorem choose_Jcl_le {b B t r : ℕ} (hn : 1 ≤ n0 b B t) :
    (Jcl b B t r).choose (n0 b B t) ≤ 2 ^ (r - 1) := by
  rw [Jcl_eq b B t r hn]
  rcases le_or_gt (min (2 ^ b) (n0 b B t * Acl b B t r / 3)) (n0 b B t) with hW | hW
  · rw [max_eq_left hW, Nat.choose_self]
    exact Nat.one_le_two_pow
  · rw [max_eq_right hW.le]
    refine choose_le_pow_aux hn hW.le (min_le_right _ _) ?_
    rw [Acl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)


/-! ### The size of the fine blocks -/

theorem logb2_self : Real.logb 2 (2 : ℝ) = 1 := by
  rw [Real.logb_self_eq_one]
  norm_num

theorem logb2_pow (b : ℕ) : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num

theorem Lam_ge_of_lt {b B q : ℕ} (hq : B < q) :
    (b : ℝ) - Real.logb 2 q ≤ Lam b B q := by
  have hqR : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le B) hq
    exact_mod_cast this
  have hmax : max (B : ℝ) (q : ℝ) = (q : ℝ) := max_eq_right (by exact_mod_cast hq.le)
  refine le_trans ?_ (le_max_right 0 _)
  rw [hmax, Real.logb_div (by positivity) (ne_of_gt hqR), logb2_pow]

set_option maxHeartbeats 1000000 in
theorem n_logb_hblk_le {c₀ : ℝ} (hc₀ : 0 < c₀) {b B t q r : ℕ}
    (hb1 : 1 ≤ b) (hbB : b ≤ B) (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (ht : t ≤ B * b)
    (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t) (hq : B < q) :
    ((n0 b B t : ℕ) : ℝ) * Real.logb 2 (hblk b B t q r)
      ≤ max 0 (aval b B t * Lam b B q - r)
        + (11 + max 0 (-(Real.logb 2 c₀))) * B := by
  have hB1 : 1 ≤ B := le_trans hb1 hbB
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hbBR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
  have hqR : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le B) hq
    exact_mod_cast this
  have hn'nn : (0 : ℝ) ≤ ((n0 b B t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnBnat : n0 b B t ≤ B := by rw [n0]; exact Nat.sub_le _ _
  have hn'B : ((n0 b B t : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnBnat
  have hdcnn : (0 : ℝ) ≤ max 0 (-(Real.logb 2 c₀)) := le_max_left _ _
  have hdcB : max 0 (-(Real.logb 2 c₀)) ≤ max 0 (-(Real.logb 2 c₀)) * B :=
    le_mul_of_one_le_right hdcnn hBR
  have hmaxnn : (0 : ℝ) ≤ max 0 (aval b B t * Lam b B q - r) := le_max_left _ _
  have hmaxge : aval b B t * Lam b B q - r ≤ max 0 (aval b B t * Lam b B q - r) :=
    le_max_right _ _
  have hLamnn := Lam_nonneg b B q
  have hLamq := Lam_ge_of_lt (b := b) (B := B) (q := q) hq
  have hLamB : Lam b B q ≤ 2 * (B : ℝ) + max 0 (-(Real.logb 2 c₀)) * B := by
    have h1 := Lam_le_lval (q := q) hc₀ hb1 hB1 hlow
    have h2 := lval_le_two_mul hb1
    linarith
  have hk : 1 ≤ kblk b B t q := by
    rw [kblk]
    exact (Nat.one_le_div_iff hn).mpr (le_trans hnBnat hq.le)
  have hk' : 1 ≤ q / n0 b B t := by rw [← kblk]; exact hk
  have hNpos : 0 < Nblk b B t q r := by
    rw [Nblk]; exact Nat.mul_pos (one_le_Jcl b B t r) hk
  have hNR : (0 : ℝ) < ((Nblk b B t q r : ℕ) : ℝ) := by exact_mod_cast hNpos
  have hh1 : 1 ≤ hblk b B t q r := by rw [hblk]; exact Nat.le_add_left 1 _
  have hh1R : (1 : ℝ) ≤ ((hblk b B t q r : ℕ) : ℝ) := by exact_mod_cast hh1
  rcases le_or_gt (2 ^ b) (Nblk b B t q r) with hNb | hNb
  · -- the blocks are already as fine as single words
    have hd : 2 ^ b / Nblk b B t q r ≤ 1 := by
      calc 2 ^ b / Nblk b B t q r ≤ 2 ^ b / 2 ^ b :=
            Nat.div_le_div_left hNb (Nat.two_pow_pos b)
        _ = 1 := Nat.div_self (Nat.two_pow_pos b)
    have h2 : hblk b B t q r ≤ 2 := by
      rw [hblk]; exact Nat.succ_le_succ hd
    have h3 : Real.logb 2 ((hblk b B t q r : ℕ) : ℝ) ≤ 1 := by
      calc Real.logb 2 ((hblk b B t q r : ℕ) : ℝ) ≤ Real.logb 2 (2 : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast h2)
        _ = 1 := logb2_self
    have h4 : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((hblk b B t q r : ℕ) : ℝ)
        ≤ ((n0 b B t : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 hn'nn
    nlinarith [mul_nonneg hdcnn (by linarith : (0 : ℝ) ≤ (B : ℝ))]
  · -- the generic case
    have hdiv1 : 1 ≤ 2 ^ b / Nblk b B t q r := (Nat.one_le_div_iff hNpos).mpr hNb.le
    have hd1 : (1 : ℝ) ≤ ((2 ^ b / Nblk b B t q r : ℕ) : ℝ) := by exact_mod_cast hdiv1
    have hdle : ((2 ^ b / Nblk b B t q r : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ b / ((Nblk b B t q r : ℕ) : ℝ) := by
      calc ((2 ^ b / Nblk b B t q r : ℕ) : ℝ)
          ≤ ((2 ^ b : ℕ) : ℝ) / ((Nblk b B t q r : ℕ) : ℝ) := Nat.cast_div_le
        _ = (2 : ℝ) ^ b / ((Nblk b B t q r : ℕ) : ℝ) := by push_cast; ring
    have hhR : ((hblk b B t q r : ℕ) : ℝ)
        ≤ 2 * ((2 : ℝ) ^ b / ((Nblk b B t q r : ℕ) : ℝ)) := by
      rw [hblk]
      push_cast
      linarith
    have hlogh : Real.logb 2 ((hblk b B t q r : ℕ) : ℝ)
        ≤ 1 + (b : ℝ) - Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) := by
      calc Real.logb 2 ((hblk b B t q r : ℕ) : ℝ)
          ≤ Real.logb 2 (2 * ((2 : ℝ) ^ b / ((Nblk b B t q r : ℕ) : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hhR
        _ = 1 + ((b : ℝ) - Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ)) := by
            rw [Real.logb_mul (by norm_num) (by positivity),
              Real.logb_div (by positivity) (ne_of_gt hNR), logb2_self, logb2_pow]
        _ = 1 + (b : ℝ) - Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) := by ring
    -- the class count is the floor, not the cap
    have hWlt : n0 b B t * Acl b B t r / 3 < 2 ^ b := by
      by_contra hcon
      have hmin : min (2 ^ b) (n0 b B t * Acl b B t r / 3) = 2 ^ b :=
        min_eq_left (not_lt.mp hcon)
      have hJ : 2 ^ b ≤ Jcl b B t r := by
        rw [Jcl_eq b B t r hn, hmin]; exact le_max_right _ _
      have hge : 2 ^ b ≤ Nblk b B t q r := by
        rw [Nblk]
        calc 2 ^ b ≤ Jcl b B t r := hJ
          _ = Jcl b B t r * 1 := (Nat.mul_one _).symm
          _ ≤ Jcl b B t r * kblk b B t q := Nat.mul_le_mul_left _ hk
      exact absurd hge (not_le.mpr hNb)
    have hmin2 : min (2 ^ b) (n0 b B t * Acl b B t r / 3) = n0 b B t * Acl b B t r / 3 :=
      min_eq_right hWlt.le
    have hqN := nat_div_two_mul (x := q) (n := n0 b B t) hn hk'
    have hqN' : (q : ℝ) < 2 * ((n0 b B t : ℕ) : ℝ) * ((kblk b B t q : ℕ) : ℝ) := by
      rw [kblk]; exact hqN
    rcases le_or_gt (n0 b B t * Acl b B t r / 3) (n0 b B t) with hWa | hWa
    · -- the forward bits buy nothing: `r = O(B)`
      have hJ : Jcl b B t r = n0 b B t := by
        rw [Jcl_eq b B t r hn, hmin2, max_eq_left hWa]
      have hA5 : Acl b B t r ≤ 5 := by
        by_contra hcon
        have h6 : 6 ≤ Acl b B t r := by omega
        have hmono : n0 b B t * 6 / 3 ≤ n0 b B t * Acl b B t r / 3 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ h6)
        have heq : n0 b B t * 6 / 3 = n0 b B t * 2 := by
          rw [Nat.mul_div_assoc _ (by norm_num : (3 : ℕ) ∣ 6)]
        rw [heq] at hmono
        exact absurd (le_trans hmono hWa) (by omega)
      have hk3 : (r - 1) / n0 b B t ≤ 2 := by
        by_contra hcon
        have h3 : 3 ≤ (r - 1) / n0 b B t := by omega
        have h8 : (8 : ℕ) ≤ Acl b B t r := by
          rw [Acl]
          calc (8 : ℕ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ ((r - 1) / n0 b B t) := Nat.pow_le_pow_right (by norm_num) h3
        exact absurd (le_trans h8 hA5) (by omega)
      have hrn : r ≤ 3 * n0 b B t := by
        have h3 : (r - 1) / n0 b B t < 3 := Nat.lt_succ_of_le hk3
        rw [Nat.div_lt_iff_lt_mul hn] at h3
        omega
      have hrB : (r : ℝ) ≤ 3 * (B : ℝ) := by
        have : r ≤ 3 * B := le_trans hrn (Nat.mul_le_mul_left 3 hnBnat)
        exact_mod_cast this
      have hNq : (q : ℝ) < 2 * ((Nblk b B t q r : ℕ) : ℝ) := by
        rw [Nblk, hJ, kblk]
        push_cast
        linarith
      have hlogN : Real.logb 2 (q : ℝ) - 1
          ≤ Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) := by
        have h1 : (q : ℝ) / 2 ≤ ((Nblk b B t q r : ℕ) : ℝ) := by linarith
        have h2 : Real.logb 2 ((q : ℝ) / 2) ≤ Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
        rw [Real.logb_div (ne_of_gt hqR) (by norm_num), logb2_self] at h2
        linarith
      have s1 : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((hblk b B t q r : ℕ) : ℝ)
          ≤ ((n0 b B t : ℕ) : ℝ) * (2 + (b : ℝ) - Real.logb 2 (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn'nn
      have s2 : ((n0 b B t : ℕ) : ℝ) * (2 + (b : ℝ) - Real.logb 2 (q : ℝ))
          ≤ ((n0 b B t : ℕ) : ℝ) * (2 + Lam b B q) :=
        mul_le_mul_of_nonneg_left (by linarith) hn'nn
      have s4 : ((n0 b B t : ℕ) : ℝ) * Lam b B q ≤ (aval b B t + 1) * Lam b B q :=
        mul_le_mul_of_nonneg_right (n0_le_aval hb1 ht) hLamnn
      nlinarith [s1, s2, s4, hmaxge, hLamB, hrB, hn'B, hdcB, hmaxnn]
    · -- the generic case: the classes are the floor of `n A / 3`
      have hJ : Jcl b B t r = n0 b B t * Acl b B t r / 3 := by
        rw [Jcl_eq b B t r hn, hmin2, max_eq_right hWa.le]
      have hApos : (0 : ℝ) < ((Acl b B t r : ℕ) : ℝ) := by
        have : 0 < Acl b B t r := by rw [Acl]; exact Nat.two_pow_pos _
        exact_mod_cast this
      have hKpos : (0 : ℝ) < ((kblk b B t q : ℕ) : ℝ) := by exact_mod_cast hk
      have hJ6 : ((n0 b B t * Acl b B t r : ℕ) : ℝ)
          < 2 * 3 * ((n0 b B t * Acl b B t r / 3 : ℕ) : ℝ) :=
        nat_div_two_mul (x := n0 b B t * Acl b B t r) (n := 3) (by norm_num)
          (le_trans hn hWa.le)
      have hJ6' : ((n0 b B t : ℕ) : ℝ) * ((Acl b B t r : ℕ) : ℝ)
          < 6 * ((Jcl b B t r : ℕ) : ℝ) := by
        rw [hJ]
        push_cast at hJ6 ⊢
        linarith
      have hNeq : ((Nblk b B t q r : ℕ) : ℝ)
          = ((Jcl b B t r : ℕ) : ℝ) * ((kblk b B t q : ℕ) : ℝ) := by
        rw [Nblk]; push_cast; ring
      have hAq : ((Acl b B t r : ℕ) : ℝ) * (q : ℝ) < 12 * ((Nblk b B t q r : ℕ) : ℝ) := by
        rw [hNeq]
        nlinarith [mul_lt_mul_of_pos_left hqN' hApos,
          mul_lt_mul_of_pos_right hJ6' hKpos]
      have hlogN : Real.logb 2 ((Acl b B t r : ℕ) : ℝ) + Real.logb 2 (q : ℝ)
          - Real.logb 2 12 ≤ Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) := by
        have h1 : ((Acl b B t r : ℕ) : ℝ) * (q : ℝ) / 12
            ≤ ((Nblk b B t q r : ℕ) : ℝ) := by linarith
        have h2 : Real.logb 2 (((Acl b B t r : ℕ) : ℝ) * (q : ℝ) / 12)
            ≤ Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num)
            (div_pos (mul_pos hApos hqR) (by norm_num)) h1
        rw [Real.logb_div (by positivity) (by norm_num),
          Real.logb_mul (ne_of_gt hApos) (ne_of_gt hqR)] at h2
        linarith
      have hlogA : (r : ℝ) - 1 - ((n0 b B t : ℕ) : ℝ)
          ≤ ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((Acl b B t r : ℕ) : ℝ) := by
        have hAval : Real.logb 2 ((Acl b B t r : ℕ) : ℝ)
            = (((r - 1) / n0 b B t : ℕ) : ℝ) := by
          rw [Acl]; push_cast; exact logb2_pow _
        rw [hAval]
        have h1 : ((n0 b B t : ℕ) : ℝ) * (((r - 1) / n0 b B t : ℕ) : ℝ)
            + (((r - 1) % n0 b B t : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_add_mod (r - 1) (n0 b B t)
        have h2 : (((r - 1) % n0 b B t : ℕ) : ℝ) < ((n0 b B t : ℕ) : ℝ) := by
          exact_mod_cast Nat.mod_lt _ hn
        have h3 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr]; norm_num
        rw [h3] at h1
        linarith
      have s1 : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 ((hblk b B t q r : ℕ) : ℝ)
          ≤ ((n0 b B t : ℕ) : ℝ)
            * (1 + (b : ℝ) - Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogh hn'nn
      have s2 : ((n0 b B t : ℕ) : ℝ)
            * (1 + (b : ℝ) - Real.logb 2 ((Nblk b B t q r : ℕ) : ℝ))
          ≤ ((n0 b B t : ℕ) : ℝ)
            * (5 + ((b : ℝ) - Real.logb 2 (q : ℝ))
              - Real.logb 2 ((Acl b B t r : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [logb_two_twelve_le]) hn'nn
      have s3 : ((n0 b B t : ℕ) : ℝ) * ((b : ℝ) - Real.logb 2 (q : ℝ))
          ≤ ((n0 b B t : ℕ) : ℝ) * Lam b B q :=
        mul_le_mul_of_nonneg_left hLamq hn'nn
      have s4 : ((n0 b B t : ℕ) : ℝ) * Lam b B q ≤ (aval b B t + 1) * Lam b B q :=
        mul_le_mul_of_nonneg_right (n0_le_aval hb1 ht) hLamnn
      nlinarith [s1, s2, s3, s4, hlogA, hmaxge, hLamB, hn'B, hdcB, hmaxnn]


/-! ### The lower estimate -/

/-- The constant of the lower estimate. -/
def KL (c₀ C₀ : ℝ) : ℝ :=
  ((2 + (bthr c₀ C₀ : ℝ) / c₀) + Real.logb 2 (bthr c₀ C₀) / 2)
    + ((5 + 1 / c₀) + max 0 (Real.logb 2 C₀) / 2)
    + (2 + (11 + max 0 (-(Real.logb 2 c₀))) / 2)

set_option maxHeartbeats 1000000 in
theorem lower9 {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {b B t r q : ℕ}
    (hb1 : 1 ≤ b) (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b)
    (ht : t ≤ B * b) (hr : 1 ≤ r) :
    -(KL c₀ C₀ * B) ≤ Real.logb 2 (Cstar9 b B t r q)
      + max 0 (aval b B t * Lam b B q - r) / 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hBpos; simp at hBpos
    · exact h
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBpos
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have havn : 0 ≤ aval b B t := aval_nonneg hb1 ht
  have havB : aval b B t ≤ (B : ℝ) := aval_le
  have hLamnn := Lam_nonneg b B q
  have hbthrnn : 0 ≤ Real.logb 2 (bthr c₀ C₀) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have : 1 ≤ bthr c₀ C₀ := by rw [bthr]; omega
    exact_mod_cast this
  have hbthrc : (0 : ℝ) ≤ (bthr c₀ C₀ : ℝ) / c₀ := by positivity
  have hC₀nn : (0 : ℝ) ≤ max 0 (Real.logb 2 C₀) := le_max_left _ _
  have hdcnn : (0 : ℝ) ≤ max 0 (-(Real.logb 2 c₀)) := le_max_left _ _
  have hc₀inv : (0 : ℝ) < 1 / c₀ := by positivity
  have hKL1 : (2 + (bthr c₀ C₀ : ℝ) / c₀) + Real.logb 2 (bthr c₀ C₀) / 2 ≤ KL c₀ C₀ := by
    rw [KL]; linarith
  have hKL2 : (5 + 1 / c₀) + max 0 (Real.logb 2 C₀) / 2 ≤ KL c₀ C₀ := by
    rw [KL]; linarith
  have hKL3 : 2 + (11 + max 0 (-(Real.logb 2 c₀))) / 2 ≤ KL c₀ C₀ := by
    rw [KL]; linarith
  rcases lt_or_ge b (bthr c₀ C₀) with hsmall | hlarge
  · -- small `b`
    have h8 := lower_small (c₀ := c₀) (C₀ := C₀) (r := (r : ℝ)) hc₀ hb1 hsmall hlow ht
      (by positivity)
    have hlv : lval b ≤ Real.logb 2 (bthr c₀ C₀) := by
      rw [lval]
      exact Real.logb_le_logb_of_le (by norm_num) hbR (by exact_mod_cast hsmall.le)
    have hF : (0 : ℝ) ≤ (B : ℝ) * Real.logb 2 (bthr c₀ C₀) := mul_nonneg hBnn hbthrnn
    have hcmp : aval b B t * lval b
        ≤ aval b B t * Lam b B q + (B : ℝ) * Real.logb 2 (bthr c₀ C₀) := by
      have h1 : aval b B t * lval b ≤ aval b B t * Real.logb 2 (bthr c₀ C₀) :=
        mul_le_mul_of_nonneg_left hlv havn
      have h2 : aval b B t * Real.logb 2 (bthr c₀ C₀)
          ≤ (B : ℝ) * Real.logb 2 (bthr c₀ C₀) :=
        mul_le_mul_of_nonneg_right havB hbthrnn
      have h3 : 0 ≤ aval b B t * Lam b B q := mul_nonneg havn hLamnn
      linarith
    have h := transfer9 ht hF h8 hcmp
    have hmul := mul_le_mul_of_nonneg_right hKL1 hBnn
    nlinarith [h, hmul]
  · -- large `b`
    have hb25 : 25000 ≤ b := by rw [bthr] at hlarge; omega
    have hbc : ⌈100 / c₀⌉₊ ≤ b := by rw [bthr] at hlarge; omega
    have hbB : b ≤ B := b_le_B hc₀ hb1 hbc hlow
    have h8L := lower_large (c₀ := c₀) (C₀ := C₀) (r := (r : ℝ)) hc₀ hC₀ hb1 hlarge hlow
      hhigh ht (by positivity)
    rcases le_or_gt q B with hqB | hqB
    · -- no more feedback than rows: Theorem 8 already suffices
      have hlv := lval_le_Lam hC₀ hb1 hB1 hhigh hqB
      have hF : (0 : ℝ) ≤ (B : ℝ) * max 0 (Real.logb 2 C₀) := mul_nonneg hBnn hC₀nn
      have hcmp : aval b B t * lval b
          ≤ aval b B t * Lam b B q + (B : ℝ) * max 0 (Real.logb 2 C₀) := by
        have h1 : aval b B t * lval b
            ≤ aval b B t * (Lam b B q + Real.logb 2 C₀) :=
          mul_le_mul_of_nonneg_left (by linarith) havn
        have h2 : aval b B t * Real.logb 2 C₀ ≤ aval b B t * max 0 (Real.logb 2 C₀) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) havn
        have h3 : aval b B t * max 0 (Real.logb 2 C₀)
            ≤ (B : ℝ) * max 0 (Real.logb 2 C₀) :=
          mul_le_mul_of_nonneg_right havB hC₀nn
        nlinarith [h1, h2, h3]
      have h := transfer9 ht hF h8L hcmp
      have hmul := mul_le_mul_of_nonneg_right hKL2 hBnn
      nlinarith [h, hmul]
    · rcases Nat.eq_zero_or_pos (n0 b B t) with hn0 | hn
      · -- every row is read: no correction term at all
        have hav0 : aval b B t = 0 := by
          have hBle : B ≤ t / b := by
            rw [n0] at hn0
            omega
          have h1 : ((B : ℕ) : ℝ) ≤ ((t / b : ℕ) : ℝ) := by exact_mod_cast hBle
          have h2 : ((t / b : ℕ) : ℝ) ≤ (t : ℝ) / b := by
            calc ((t / b : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ) / ((b : ℕ) : ℝ) := Nat.cast_div_le
              _ = (t : ℝ) / b := by ring
          have h3 : aval b B t ≤ 0 := by rw [aval]; linarith
          linarith
        have hcmp : aval b B t * lval b ≤ aval b B t * Lam b B q + 0 := by
          rw [hav0]; simp
        have h := transfer9 ht le_rfl h8L hcmp
        have hmul := mul_le_mul_of_nonneg_right hKL2 hBnn
        nlinarith [h, hmul]
      · -- the feedback construction
        have hnBnat : n0 b B t ≤ B := by rw [n0]; exact Nat.sub_le _ _
        have hk : 1 ≤ kblk b B t q := by
          rw [kblk]
          exact (Nat.one_le_div_iff hn).mpr (le_trans hnBnat hqB.le)
        have hch := choose_Jcl_le (b := b) (B := B) (t := t) (r := r) hn
        have hlb := Cstar9_lower b B t q r hr hn hk hch
        have hh1 : 1 ≤ hblk b B t q r := by rw [hblk]; exact Nat.le_add_left 1 _
        have hhpos : (0 : ℝ) < ((hblk b B t q r : ℕ) : ℝ) := by exact_mod_cast hh1
        have hsqpos : (0 : ℝ) < Real.sqrt ((hblk b B t q r : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr hhpos
        have hlogsqrt : Real.logb 2 (Real.sqrt ((hblk b B t q r : ℕ) : ℝ))
            = Real.logb 2 ((hblk b B t q r : ℕ) : ℝ) / 2 := by
          rw [Real.logb, Real.logb, Real.log_sqrt (le_of_lt hhpos)]
          ring
        have hval : Real.logb 2 ((1 / (3 * Real.sqrt ((hblk b B t q r : ℕ) : ℝ)))
              ^ n0 b B t)
            = -(((n0 b B t : ℕ) : ℝ)
              * (Real.logb 2 3 + Real.logb 2 ((hblk b B t q r : ℕ) : ℝ) / 2)) := by
          rw [Real.logb_pow, one_div, Real.logb_inv,
            Real.logb_mul (by norm_num) (ne_of_gt hsqpos), hlogsqrt]
          ring
        have hposw : (0 : ℝ)
            < (1 / (3 * Real.sqrt ((hblk b B t q r : ℕ) : ℝ))) ^ n0 b B t :=
          pow_pos (by positivity) _
        have hmono : Real.logb 2 ((1 / (3 * Real.sqrt ((hblk b B t q r : ℕ) : ℝ)))
              ^ n0 b B t) ≤ Real.logb 2 (Cstar9 b B t r q) :=
          Real.logb_le_logb_of_le (by norm_num) hposw hlb
        rw [hval] at hmono
        have hnum := n_logb_hblk_le (c₀ := c₀) (r := r) hc₀ hb1 hbB hlow ht hr hn hqB
        have hn'nn : (0 : ℝ) ≤ ((n0 b B t : ℕ) : ℝ) := Nat.cast_nonneg _
        have hn'B : ((n0 b B t : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnBnat
        have h3 : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 3 ≤ ((n0 b B t : ℕ) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left logb_two_three_le hn'nn
        have hmul := mul_le_mul_of_nonneg_right hKL3 hBnn
        nlinarith [hmono, hnum, h3, hmul, mul_nonneg hdcnn hBnn]


/-! ### The main estimate -/

theorem theorem9_bounds : Theorem9Bounds := by
  intro c₀ C₀ hc₀ hC₀
  refine ⟨max (KU c₀ C₀) (KL c₀ C₀), ?_⟩
  intro b B t r q hb1 hlow hhigh ht hr
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBpos
  refine ⟨Cstar9_pos ht, ?_⟩
  have hEq : ((B : ℝ) - (t : ℝ) / b) * Lam b B q = aval b B t * Lam b B q := rfl
  rw [hEq, abs_le]
  constructor
  · refine le_trans ?_ (lower9 hc₀ hC₀ hb1 hlow hhigh ht hr)
    have h2 : KL c₀ C₀ * (B : ℝ) ≤ max (KU c₀ C₀) (KL c₀ C₀) * B :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hBnn
    linarith
  · refine le_trans (upper9 hc₀ hC₀ hb1 hlow hhigh ht) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBnn

end

end ReadPrice

end SelectiveLookup
