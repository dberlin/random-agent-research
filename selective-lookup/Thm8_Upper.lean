module

public import Thm8_Cover
public import Thm8_Assemble
public import Thm8_Attain

/-!
# Theorem 8: the upper bound

Paper, end of "Choosing the cylinder after seeing the table": the expected maximum of
squares at `m` free rows is at most `exp(O(B)) b^(-a) 2^(-s_m B)(4+s_m)^(2B) ≤ exp(O(B)) b^(-a)`
since `2^(-s)(4+s)^2` is bounded for `s ≥ -3`; summing over at most `B+1` row counts and `2^r`
messages gives `Corr² ≤ exp(O(B)) 2^r b^(-a)`.

Here the constants are explicit: `E W₀ ≤ e^{10B}(1 + 3bB/M)^B`, each row count contributes at
most `e^{13B} b^{-a}` and the sum at most `e^{14B} b^{-a}`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### The expected weight -/

theorem nOf_mul_le {b B : ℕ} (hb : 1 ≤ b) (hbB : b ≤ B) : b * nOf b B ≤ 9 * B := by
  have h1 : 8 * B / b ^ 2 * b ^ 2 ≤ 8 * B := Nat.div_mul_le_self _ _
  have hbb : b ≤ b ^ 2 := by nlinarith
  have h2 : b * (8 * B / b ^ 2) ≤ b ^ 2 * (8 * B / b ^ 2) :=
    Nat.mul_le_mul_right _ hbb
  have h3 : b * (8 * B / b ^ 2) ≤ 8 * B := by
    calc b * (8 * B / b ^ 2) ≤ b ^ 2 * (8 * B / b ^ 2) := h2
      _ = 8 * B / b ^ 2 * b ^ 2 := by ring
      _ ≤ 8 * B := h1
  have : b * nOf b B = b * (8 * B / b ^ 2) + b := by rw [nOf]; ring
  omega

/-- `E W₀ ≤ e^{10B} (1 + 3bB/M)^B`. -/
theorem expect_weight0_le {b B : ℕ} (hb : 1 ≤ b) (hbB : b ≤ B) :
    (𝔼 x, weight0 b B (ellOf b) (nOf b B) x)
      ≤ Real.exp (13 * (B : ℝ)) * (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B := by
  have hcard : ((univ : Finset (Tuple b B)).card : ℝ) = ((2 : ℝ) ^ b) ^ B := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ b) ^ B := by positivity
  rw [Finset.expect_eq_sum_div_card, hcard, div_le_iff₀ hpos]
  have hsum := sum_weight0_le b B (ellOf b) (nOf b B)
  have hpow3 : (3 : ℝ) ^ (b * nOf b B) ≤ Real.exp (13 * (B : ℝ)) := by
    have h1 : (3 : ℝ) ^ (b * nOf b B) ≤ (3 : ℝ) ^ (9 * B) :=
      pow_le_pow_right₀ (by norm_num) (nOf_mul_le hb hbB)
    have h2 : (3 : ℝ) ^ (9 * B) = Real.exp (Real.log 3 * (9 * B : ℕ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) (9 * B), Real.rpow_def_of_pos (by norm_num)]
    have hlog3 : Real.log 3 ≤ 1.3863 := by
      have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]
        norm_num
      have hlog2u : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
      rw [h4] at h34
      linarith
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
    have hcast : (((9 * B : ℕ)) : ℝ) = 9 * (B : ℝ) := by push_cast; ring
    rw [h2, hcast] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hfac : ((2 : ℝ) ^ b + 3 * b * B) ^ B
      = (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * ((2 : ℝ) ^ b) ^ B := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc ∑ x, weight0 b B (ellOf b) (nOf b B) x
      ≤ (3 : ℝ) ^ (b * nOf b B) * ((2 : ℝ) ^ b + 3 * b * B) ^ B := hsum
    _ ≤ Real.exp (13 * (B : ℝ)) * ((2 : ℝ) ^ b + 3 * b * B) ^ B := by
        refine mul_le_mul_of_nonneg_right hpow3 (by positivity)
    _ = Real.exp (13 * (B : ℝ)) * (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * ((2 : ℝ) ^ b) ^ B := by
        rw [hfac]; ring

/-! ### The bounded factor `2^{-s}(s+6)^2` -/

/-- `25 (s+6)^2 2^{-s} ≤ e^{11}` for `s ≥ -3`. -/
theorem const_bound {s : ℝ} (hs : -3 ≤ s) :
    25 * (s + 6) ^ 2 * Real.exp (-(s * Real.log 2)) ≤ Real.exp 11 := by
  have hv : (3 : ℝ) ≤ s + 6 := by linarith
  have hw0 : 0 ≤ Real.sqrt (s + 6) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (s + 6) ^ 2 = s + 6 := Real.sq_sqrt (by linarith)
  have hwpos : 0 < Real.sqrt (s + 6) := by nlinarith
  have hlogw : Real.log (Real.sqrt (s + 6)) ≤ Real.sqrt (s + 6) - 1 :=
    Real.log_le_sub_one_of_pos hwpos
  have hlogv : Real.log (s + 6) = 2 * Real.log (Real.sqrt (s + 6)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h25 : (25 : ℝ) ≤ Real.exp 4 := by
    have hhalf : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
    have h8 : Real.exp 4 = (Real.exp 0.5) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hp8 : (1.5 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 0.5) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hhalf 8
    rw [h8]
    nlinarith [hp8]
  have hlog2l : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hlog2u : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hsq : (s + 6) ^ 2 = Real.exp (2 * Real.log (s + 6)) := by
    have h : Real.log ((s + 6) ^ 2) = 2 * Real.log (s + 6) := by
      rw [Real.log_pow]; norm_num
    rw [← h, Real.exp_log (by nlinarith)]
  calc 25 * (s + 6) ^ 2 * Real.exp (-(s * Real.log 2))
      ≤ Real.exp 4 * Real.exp (2 * Real.log (s + 6)) * Real.exp (-(s * Real.log 2)) := by
        have h1 : (0 : ℝ) ≤ (s + 6) ^ 2 := sq_nonneg _
        have h2 : (0 : ℝ) ≤ Real.exp (-(s * Real.log 2)) := (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h25 h1) h2
        rw [← hsq]
        exact hmul
    _ = Real.exp (4 + 2 * Real.log (s + 6) + -(s * Real.log 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp 11 := by
        refine Real.exp_le_exp.mpr ?_
        rw [hlogv]
        have hsw : s = Real.sqrt (s + 6) ^ 2 - 6 := by rw [hw2]; ring
        nlinarith [hlogw, hw0, hlog2l, hlog2u, sq_nonneg (Real.sqrt (s + 6) - 2.886),
          hwpos]

/-! ### The term at one row count -/

theorem sval_mul {b B t m : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) :
    ((m : ℝ) - aval b B t) * Real.log b = sval b B t m * B * Real.log 2 := by
  have hl1 : 1 ≤ lval b := one_le_lval hb
  have hlne : lval b ≠ 0 := by linarith
  have hBne : (B : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlb : Real.log b = lval b * Real.log 2 := by
    rw [lval, Real.logb]
    field_simp
  rw [sval, Lval, hlb]
  field_simp

theorem coverK_ge_two (b B t m : ℕ) : 2 ≤ coverK b B t m := by
  rw [coverK]; omega

/-- Each row count contributes at most `e^{13B} b^{-a}`. -/
theorem term_bound {b B t : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) {m : ℕ}
    (hm : m ∈ coverS b B t) :
    Real.exp (B : ℝ) * (2 * (coverK b B t m : ℝ) - 1) ^ m * (Real.exp m / (b : ℝ) ^ m)
      ≤ Real.exp (13 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b)) := by
  have hmB : m ≤ B := by
    have h1 := (mem_filter.mp hm).1
    have := mem_range.mp h1
    omega
  have hmBR : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmB
  have hs3 : (-3 : ℝ) ≤ sval b B t m := (mem_filter.mp hm).2
  set s : ℝ := sval b B t m with hs
  have hbpos : (0 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hbpow : (b : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log b) := by
    rw [Real.exp_nat_mul, Real.exp_log hbpos]
  set D : ℝ := 2 * (coverK b B t m : ℝ) - 1 with hD
  have hK2 : (2 : ℝ) ≤ (coverK b B t m : ℝ) := by exact_mod_cast coverK_ge_two b B t m
  have hD0 : (0 : ℝ) ≤ D := by rw [hD]; linarith
  have hsq9 : (9 : ℝ) ≤ (s + 6) ^ 2 := by nlinarith [hs3]
  have hKle : (coverK b B t m : ℝ) ≤ 12 * (s + 6) ^ 2 + 3 := by
    have hc : ((⌈12 * (s + 6) ^ 2⌉₊ : ℕ) : ℝ) ≤ 12 * (s + 6) ^ 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hcast : ((coverK b B t m : ℕ) : ℝ) = ((⌈12 * (s + 6) ^ 2⌉₊ : ℕ) : ℝ) + 2 := by
      rw [coverK, ← hs]; push_cast; ring
    rw [hcast]
    linarith
  have hDle : D ≤ 25 * (s + 6) ^ 2 := by rw [hD]; nlinarith [hKle, hsq9]
  -- the constant
  have hconst := const_bound hs3
  have hexp11 : 25 * (s + 6) ^ 2 ≤ Real.exp (11 + s * Real.log 2) := by
    have h1 : Real.exp (11 + s * Real.log 2)
        = Real.exp 11 * Real.exp (s * Real.log 2) := Real.exp_add _ _
    have h2 : (0 : ℝ) < Real.exp (s * Real.log 2) := Real.exp_pos _
    have h3 : Real.exp (-(s * Real.log 2)) * Real.exp (s * Real.log 2) = 1 := by
      rw [← Real.exp_add]; simp
    rw [h1]
    nlinarith [hconst, h2, h3]
  have hnn : (0 : ℝ) ≤ 11 + s * Real.log 2 := by
    have hlog2u : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
    have hlog2p : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [hs3]
  have hDpow : D ^ m ≤ Real.exp ((11 + s * Real.log 2) * B) := by
    calc D ^ m ≤ (Real.exp (11 + s * Real.log 2)) ^ m :=
          pow_le_pow_left₀ hD0 (hDle.trans hexp11) m
      _ = Real.exp ((11 + s * Real.log 2) * m) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((11 + s * Real.log 2) * B) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmBR hnn)
  -- assemble
  have hLHS : Real.exp (B : ℝ) * D ^ m * (Real.exp m / (b : ℝ) ^ m)
      = Real.exp ((B : ℝ) + m - m * Real.log b) * D ^ m := by
    rw [hbpow, Real.exp_sub, Real.exp_add]
    field_simp
  have hident : ((m : ℝ) - aval b B t) * Real.log b = s * B * Real.log 2 :=
    sval_mul hb hB
  rw [hLHS, ← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left hDpow (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  nlinarith [hident, hmBR, hBnn]

/-- The whole sum over row counts. -/
theorem sum_term_bound {b B t : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) :
    ∑ m ∈ coverS b B t, Real.exp (B : ℝ) * (2 * (coverK b B t m : ℝ) - 1) ^ m *
        (Real.exp m / (b : ℝ) ^ m)
      ≤ Real.exp (14 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b)) := by
  have hcard : ((coverS b B t).card : ℝ) ≤ (B : ℝ) + 1 := by
    have h1 : (coverS b B t).card ≤ (range (B + 1)).card := card_le_card (filter_subset _ _)
    rw [card_range] at h1
    have : ((coverS b B t).card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hexpB : (B : ℝ) + 1 ≤ Real.exp (B : ℝ) := Real.add_one_le_exp _
  calc ∑ m ∈ coverS b B t, Real.exp (B : ℝ) * (2 * (coverK b B t m : ℝ) - 1) ^ m *
        (Real.exp m / (b : ℝ) ^ m)
      ≤ ∑ _m ∈ coverS b B t, Real.exp (13 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b)) :=
        sum_le_sum fun m hm => term_bound hb hB hm
    _ = ((coverS b B t).card : ℝ) *
          (Real.exp (13 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (B : ℝ) * (Real.exp (13 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b))) := by
        refine mul_le_mul_of_nonneg_right (hcard.trans hexpB) (by positivity)
    _ = Real.exp (14 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ### The correlation bound -/

theorem corr_sq_le_upper {b B t n : ℕ} (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b) (hbB : b ≤ B)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B))
    (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B))
    (hdepth : ∀ g u, (dec g u).depth ≤ t) :
    corr enc dec ^ 2 ≤ (n : ℝ) * (Real.exp (27 * (B : ℝ)) *
      (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * Real.exp (-(aval b B t * Real.log b))) := by
  obtain ⟨𝓕, hex, hcov, hsize⟩ := exists_cover hb hB ht hell hpw hln
  have hmain := corr_sq_le_family (b := b) (B := B) (by omega) hB t (coverS b B t) 𝓕 hex hcov
    (coverK b B t) (fun m => by have := coverK_ge_two b B t m; omega) (B : ℝ) hsize enc dec hdepth
  have hW := expect_weight0_le (b := b) (B := B) (by omega) hbB
  have hW0 : (0 : ℝ) ≤ 𝔼 x, weight0 b B (ellOf b) (nOf b B) x :=
    expect_nonneg fun x _ => (weight0_pos b B _ _ (by omega) x).le
  have hS := sum_term_bound (b := b) (B := B) (t := t) (by omega) hB
  have hSnn : (0 : ℝ) ≤ ∑ m ∈ coverS b B t, Real.exp (B : ℝ) *
      (2 * (coverK b B t m : ℝ) - 1) ^ m * (Real.exp m / (b : ℝ) ^ m) := by
    refine sum_nonneg fun m _ => ?_
    have hK2 : (2 : ℝ) ≤ (coverK b B t m : ℝ) := by exact_mod_cast coverK_ge_two b B t m
    have : (0 : ℝ) ≤ 2 * (coverK b B t m : ℝ) - 1 := by linarith
    positivity
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hfac : (0 : ℝ) ≤ (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B := by positivity
  calc corr enc dec ^ 2 ≤ _ := hmain
    _ ≤ (Real.exp (13 * (B : ℝ)) * (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B) *
          ((n : ℝ) * (Real.exp (14 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log b)))) := by
        refine mul_le_mul hW (mul_le_mul_of_nonneg_left hS hnn) (by positivity) (by positivity)
    _ = (n : ℝ) * (Real.exp (27 * (B : ℝ)) *
          (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * Real.exp (-(aval b B t * Real.log b))) := by
        rw [show (27 : ℝ) * (B : ℝ) = 13 * (B : ℝ) + 14 * (B : ℝ) by ring, Real.exp_add]
        ring

theorem Cstar_le_upper {b B t : ℕ} {r C₀ : ℝ} (hr : 0 ≤ r) (hC₀ : 0 < C₀)
    (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b) (hbB : b ≤ B)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B))
    (hreg : (B : ℝ) * b ≤ C₀ * 2 ^ b) :
    Cstar b B t r ≤ Real.exp ((r * Real.log 2 - aval b B t * Real.log b) / 2
      + (14 + Real.log (1 + 3 * C₀)) * B) := by
  set E : ℝ := (r * Real.log 2 - aval b B t * Real.log b) / 2
      + (14 + Real.log (1 + 3 * C₀)) * B with hE
  have hC : 0 < Real.log (1 + 3 * C₀) := Real.log_pos (by linarith)
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hpowb : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hfac : (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B ≤ Real.exp ((B : ℝ) * Real.log (1 + 3 * C₀)) := by
    have h1 : 1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b ≤ 1 + 3 * C₀ := by
      have hd : 3 * (b : ℝ) * B / (2 : ℝ) ^ b ≤ 3 * C₀ := by
        rw [div_le_iff₀ hpowb]
        nlinarith [hreg]
      linarith
    have h2 : (0 : ℝ) ≤ 1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b := by positivity
    have h3 : (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B ≤ (1 + 3 * C₀) ^ B :=
      pow_le_pow_left₀ h2 h1 B
    have h4 : (1 + 3 * C₀ : ℝ) ^ B = Real.exp (Real.log (1 + 3 * C₀) * (B : ℕ)) := by
      rw [← Real.rpow_natCast (1 + 3 * C₀) B, Real.rpow_def_of_pos (by linarith)]
    rw [h4] at h3
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    ring_nf
    exact le_rfl
  refine Cstar_le hr ?_
  rintro c ⟨n, enc, dec, hn, hdep, rfl⟩
  have hc0 : 0 ≤ corr enc dec := corr_nonneg enc dec
  have hsq := corr_sq_le_upper hb hB ht hbB hell hpw hln enc dec hdep
  have hnexp : (n : ℝ) ≤ Real.exp (r * Real.log 2) := by
    refine hn.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hbound : corr enc dec ^ 2 ≤ Real.exp (2 * E) := by
    have hstep : corr enc dec ^ 2 ≤ Real.exp (r * Real.log 2) *
        (Real.exp (27 * (B : ℝ)) * Real.exp ((B : ℝ) * Real.log (1 + 3 * C₀)) *
          Real.exp (-(aval b B t * Real.log b))) := by
      refine hsq.trans ?_
      refine mul_le_mul hnexp ?_ (by positivity) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    refine hstep.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hE]
    nlinarith [hC, hBnn]
  have hepos : (0 : ℝ) < Real.exp E := Real.exp_pos _
  have hsq2 : Real.exp (2 * E) = Real.exp E ^ 2 := by
    rw [show (2 : ℝ) * E = E + E by ring, Real.exp_add]; ring
  rw [hsq2] at hbound
  nlinarith [hbound, hc0, hepos]

end

end ReadPrice

end SelectiveLookup
