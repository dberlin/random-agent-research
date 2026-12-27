module

public import Thm8_Regime

/-!
# Theorem 8: rounding the free dimension only once

The manuscript uses `⌈4 log₂ b⌉`, not `4 ⌈log₂ b⌉`. We use the same dyadic
row selection and sampling bounds, with the truncation applied at the new
threshold. In particular the numerical hypothesis in `exists_cover` involves
only the smaller dimension, not the old one.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice.Cutoff

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B t : ℕ}

/-- Number of free bits per free row in the paper. -/
def ell (b : ℕ) : ℕ := ⌈4 * lval b⌉₊

/-- The exact integer threshold for the load argument. -/
theorem ell_le_iff (hb : 1 ≤ b) (j : ℕ) : ell b ≤ j ↔ b ^ 4 ≤ 2 ^ j := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog : Real.logb 2 (2 : ℝ) = 1 := by
    rw [Real.logb, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have h : Real.logb 2 ((b : ℝ) ^ 4) ≤ Real.logb 2 ((2 : ℝ) ^ j) ↔
      (b : ℝ) ^ 4 ≤ (2 : ℝ) ^ j := by
    constructor
    · exact fun h => le_of_not_gt fun h' =>
        (Real.logb_lt_logb (by norm_num) (by positivity) h').not_ge h
    · exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
  rw [Real.logb_pow, Real.logb_pow, hlog, mul_one] at h
  rw [ell, Nat.ceil_le, lval]
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  norm_cast

theorem ell_eq_clog (hb : 1 ≤ b) : ell b = Nat.clog 2 (b ^ 4) := by
  apply le_antisymm
  · exact (ell_le_iff hb _).mpr (Nat.le_pow_clog (by norm_num) _)
  · exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ((ell_le_iff hb _).mp le_rfl)

theorem pow_ell (hb : 1 ≤ b) : b ^ 4 ≤ 2 ^ ell b := (ell_le_iff hb _).mp le_rfl

theorem one_le_ell (hb : 2 ≤ b) : 1 ≤ ell b := by
  have h : (1 : ℝ) ≤ ell b := le_trans (by linarith [one_le_lval hb])
    (Nat.le_ceil (4 * lval b))
  exact_mod_cast h

/-- The old rounding spends at most three extra free bits. -/
theorem compare_ellOf (hb : 1 ≤ b) : ell b ≤ ellOf b ∧ ellOf b ≤ ell b + 3 := by
  refine ⟨(ell_le_iff hb _).mpr (pow_ellOf b), ?_⟩
  by_cases h : 2 ≤ b
  · have hpow := Nat.pow_pred_clog_lt_self 2 h
    have hp : 2 ^ (4 * (Nat.clog 2 b - 1)) < 2 ^ ell b := by
      rw [pow_mul']
      exact (Nat.pow_lt_pow_left hpow (by decide : (4 : ℕ) ≠ 0)).trans_le (pow_ell hb)
    have he : 4 * (Nat.clog 2 b - 1) < ell b := lt_of_not_ge fun h' =>
      hp.not_ge (Nat.pow_le_pow_right (by decide) h')
    unfold ellOf
    omega
  · have hb1 : b = 1 := by omega
    simp [hb1, ellOf]

/-- For `b = 1` the dimension is zero. For `2 ≤ b < 16` no nonempty
row set can have the specified dimension. This is separate from the
stronger condition used to bound the cost of truncating short rows. -/
theorem ell_fits_iff (hb : 1 ≤ b) : ell b ≤ b ↔ b = 1 ∨ 16 ≤ b := by
  rw [ell_le_iff hb]
  by_cases h : 16 ≤ b
  · refine iff_of_true ?_ (Or.inr h)
    induction b, h using Nat.le_induction with
    | base => norm_num
    | succ b h ih =>
      have hstep : (b + 1) ^ 4 ≤ 2 * b ^ 4 := by
        have hh := Nat.pow_le_pow_left (show 16 * (b + 1) ≤ 17 * b by omega) 4
        rw [mul_pow, mul_pow] at hh
        norm_num at hh
        omega
      rw [pow_succ 2 b]
      omega
  · have hb' : b ≤ 15 := by omega
    interval_cases b <;> norm_num

/-- A sufficient finite threshold for the truncation error. Above `2^11`,
`log₂ b ≤ 11 √(b/2048)` by the tangent bound on the natural logarithm. -/
theorem truncation_le (hb : 2048 ≤ b) : 4 * (ell b : ℝ) * lval b ≤ (b : ℝ) := by
  have hbR : (2048 : ℝ) ≤ b := by exact_mod_cast hb
  set w := Real.sqrt ((b : ℝ) / 2048)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = (b : ℝ) / 2048 := Real.sq_sqrt (by linarith)
  have hw : 1 ≤ w := by nlinarith
  have hl : 1 ≤ lval b := one_le_lval (by omega)
  have hlog : Real.log (b : ℝ) = 11 * Real.log 2 + 2 * Real.log w := by
    rw [show (b : ℝ) = (2 : ℝ) ^ 11 * w ^ 2 by rw [hw2]; ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hu : lval b ≤ 11 * w := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    rw [← log_eq_lval (by omega), hlog]
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < w by linarith),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have he : (ell b : ℝ) ≤ 45 * w := by
    have he' : (ell b : ℝ) < 4 * lval b + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  nlinarith [mul_le_mul he hu (by linarith : 0 ≤ lval b) (by positivity : 0 ≤ 45 * w)]

/-- At `2049` the new truncation estimate holds but the old one fails. -/
theorem strict_improvement :
    4 * (ell 2049 : ℝ) * lval 2049 ≤ 2049 ∧ 2049 < 4 * (ellOf 2049 : ℝ) * lval 2049 := by
  constructor
  · simpa using truncation_le (b := 2049) (by decide)
  · have hc : 11 < Nat.clog 2 2049 := by
      rw [← not_le, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      norm_num
    have he : (48 : ℝ) ≤ ellOf 2049 := by
      exact_mod_cast (show 48 ≤ ellOf 2049 by unfold ellOf; omega)
    have hl : 11 < lval 2049 := by
      have h : Real.logb 2 ((2 : ℝ) ^ 11) < lval 2049 :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
      rw [Real.logb_pow, show Real.logb 2 (2 : ℝ) = 1 by
        rw [Real.logb, div_self (ne_of_gt (Real.log_pos (by norm_num)))]] at h
      norm_num at h
      exact h
    nlinarith

/-- Fraction of unread bits, discarding rows with fewer than `2ℓ`. -/
def frac (P : Finset (Pos b B)) (i : Fin B) : ℝ :=
  if 2 * ell b ≤ rowUnread P i then (rowUnread P i : ℝ) / b else 0

private theorem frac_sum (hb : 0 < b) (P : Finset (Pos b B)) (hP : P.card ≤ t) :
    aval b B t - 2 * (ell b : ℝ) * B / b ≤ ∑ i, frac P i := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrow (i : Fin B) : (b : ℝ) - (rowReads P i).card - 2 * (ell b : ℝ) ≤ frac P i * b := by
    have hr : (rowReads P i).card ≤ b := by simpa using card_le_univ (rowReads P i)
    have hcast : (rowUnread P i : ℝ) = (b : ℝ) - (rowReads P i).card := Nat.cast_sub hr
    rw [← hcast, frac]
    split_ifs with h
    · rw [div_mul_cancel₀ _ hbR.ne']
      exact sub_le_self _ (by positivity)
    · rw [zero_mul, sub_nonpos]
      exact_mod_cast le_of_not_ge h
  have hsum := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum, sum_rowReads, ← sum_mul] at hsum
  apply le_of_mul_le_mul_right _ hbR
  rw [aval, sub_mul, sub_mul, div_mul_cancel₀ _ hbR.ne', div_mul_cancel₀ _ hbR.ne']
  linarith [show (P.card : ℝ) ≤ t by exact_mod_cast hP]

/-- Applying the dyadic maximization with truncation at the exact cutoff. -/
theorem cover_key (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b)
    (he : 4 * (ell b : ℝ) * lval b ≤ (b : ℝ)) (P : Finset (Pos b B)) (hP : P.card ≤ t) :
    ∃ m ∈ coverS b B t, prval b B t m * ((maskSpace b B (ell b) m).card : ℝ) ≤
      ((maskAvoid (ell b) m P).card : ℝ) := by
  have hbR : (0 : ℝ) < b := by positivity
  have hBR : (0 : ℝ) < B := by positivity
  have hl := one_le_lval (b := b) (by omega)
  have hl0 : 0 < lval b := by linarith
  have he1 : (1 : ℝ) ≤ ell b := by exact_mod_cast one_le_ell (b := b) (by omega)
  have hpw : 4 * lval b ≤ (2 : ℝ) ^ b := by
    have hpow : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    nlinarith
  have hq0 (i : Fin B) : 0 ≤ frac P i := by unfold frac; split <;> positivity
  have hq1 (i : Fin B) : frac P i ≤ 1 := by
    unfold frac
    split
    · rw [div_le_one hbR]
      exact_mod_cast (show rowUnread P i ≤ b from Nat.sub_le _ _)
    · norm_num
  have hA : 2 * (ell b : ℝ) * B / b ≤ Lval b B / 2 := by
    rw [Lval, div_le_div_iff₀ hbR (by norm_num), div_mul_eq_mul_div, le_div_iff₀ hl0]
    linarith [mul_le_mul_of_nonneg_right he hBR.le]
  have hK : (B : ℝ) * (1/2 : ℝ) ^ b ≤ Lval b B / 4 := by
    rw [Lval, div_pow, one_pow, div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hpw hBR.le]
  obtain ⟨k, -, hs, hpos, hsum⟩ := dyadic_choice (frac P) b hb hq0 hq1 _ _ _
    (aval_nonneg (by omega) ht) (by unfold Lval; positivity) (frac_sum (by omega) P hP) hA hK
  let G := levelSet (frac P) k
  let m := G.card
  let s := sval b B t m
  change (-3 : ℝ) ≤ s at hs
  change ∑ i ∈ G, Real.logb 2 (frac P i)⁻¹ ≤ Lval b B * (s + 6) ^ 2 at hsum
  have hm : m ≤ B := by simpa [m] using card_le_univ G
  have hrow (i) (hi : i ∈ G) : 2 * ell b ≤ rowUnread P i := by
    by_contra h
    simpa [frac, h] using hpos i hi
  have hf := maskAvoid_fraction (ell b) m P (G := G) rfl hm (by omega) hrow
  have hpr : prval b B t m * (B.choose m : ℝ) ≤
      ∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ell b) := by
    have hch : (B.choose m : ℝ) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast (show B.choose m ≤ 2 ^ B by
        rw [← Nat.sum_range_choose]
        exact single_le_sum (f := fun j => B.choose j) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by omega)))
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hprod : (∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ell b)) =
        Real.exp (-(2 * (ell b : ℝ) * Real.log 2) * ∑ i ∈ G, Real.logb 2 (frac P i)⁻¹) := by
      rw [mul_sum, Real.exp_sum]
      refine prod_congr rfl fun i hi => ?_
      rw [← show frac P i = (rowUnread P i : ℝ) / b by simp [frac, hrow i hi],
        Real.logb, Real.log_inv, show -(2 * (ell b : ℝ) * Real.log 2) *
          (-Real.log (frac P i) / Real.log 2) = ((2 * ell b : ℕ) : ℝ) * Real.log (frac P i) by
            push_cast; field_simp, ← Real.log_pow, Real.exp_log (pow_pos (hpos i hi) _)]
    refine (mul_le_mul_of_nonneg_left hch (prval_pos b B t m).le).trans ?_
    rw [hprod, prval]
    have he5 : (ell b : ℝ) ≤ 5 * lval b := by
      have he' : (ell b : ℝ) < 4 * lval b + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have heL : 2 * (ell b : ℝ) * Real.log 2 * Lval b B ≤ 10 * B := by
      rw [Lval, mul_div_assoc', div_le_iff₀ hl0]
      have h' : 2 * (ell b : ℝ) * Real.log 2 ≤ 10 * lval b := by
        nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (ell b)]
      linarith [mul_le_mul_of_nonneg_right h' hBR.le]
    have hsq : 1 ≤ (s + 6) ^ 2 := by nlinarith
    have hcoef : 0 ≤ 2 * (ell b : ℝ) * Real.log 2 := by positivity
    have hp : (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hp, ← Real.exp_add, Real.exp_le_exp]
    change -(12 * (B : ℝ) * (s + 6) ^ 2) + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left hsum hcoef,
      mul_le_mul_of_nonneg_right heL (sq_nonneg (s + 6)),
      mul_le_mul_of_nonneg_left hsq hBR.le, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hBR.le]
  refine ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩, ?_⟩
  have hch : (0 : ℝ) < B.choose m := by exact_mod_cast Nat.choose_pos hm
  apply le_of_mul_le_mul_left _ hch
  rw [← mul_assoc, mul_comm (B.choose m : ℝ)]
  exact (mul_le_mul_of_nonneg_right hpr (Nat.cast_nonneg _)).trans hf

private theorem sampling_bound (m : ℕ) : (Fintype.card (Finset (Pos b B)) : ℝ) *
    (1 - prval b B t m) ^ Nval b B t m < 1 := by
  set p := prval b B t m
  have hp := prval_pos b B t m
  have hp1 := prval_le_one b B t m
  have hN : (B : ℝ) * b < (Nval b B t m : ℝ) * p := by
    rw [← div_lt_iff₀ hp, Nval, Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hpw := pow_le_pow_left₀ (sub_nonneg.mpr hp1)
    (show 1 - p ≤ Real.exp (-p) by linarith [Real.add_one_le_exp (-p)]) (Nval b B t m)
  refine (mul_le_mul_of_nonneg_left hpw (Nat.cast_nonneg _)).trans_lt ?_
  rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_nat_mul,
    show (2 : ℝ) ^ (B * b) = Real.exp (((B * b : ℕ) : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add, Real.exp_lt_one_iff]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ (B : ℝ) * b by positivity)]

/-- Mask families of the stated dimension for every allowed probe pattern. -/
theorem exists_cover (hb : 4 ≤ b) (hbB : b ≤ B) (ht : t ≤ B * b)
    (he : 4 * (ell b : ℝ) * lval b ≤ (b : ℝ)) :
    ∃ F : ℕ → Finset (Mask b B),
      (∀ m, ∀ ω ∈ F m, ω.Exact (ell b) ∧ ω.1.card = m) ∧
      (∀ P : Finset (Pos b B), P.card ≤ t →
        ∃ m ∈ coverS b B t, ∃ ω ∈ F m, ∀ p ∈ P, ¬ ω.free p) ∧
      (∀ m, ((F m).card : ℝ) ≤ Real.exp ((B : ℝ) * coverK b B t m)) := by
  have hB : 1 ≤ B := by omega
  have heb : ell b ≤ b := by
    have h : (ell b : ℝ) ≤ b := by
      nlinarith [one_le_lval (b := b) (by omega), Nat.cast_nonneg (α := ℝ) (ell b)]
    exact_mod_cast h
  let Good (m : ℕ) (P : Finset (Pos b B)) :=
    if prval b B t m * ((maskSpace b B (ell b) m).card : ℝ) ≤ ((maskAvoid (ell b) m P).card : ℝ)
    then maskAvoid (ell b) m P else maskSpace b B (ell b) m
  have hF (m : ℕ) : ∃ F : Finset (Mask b B), F ⊆ maskSpace b B (ell b) m ∧
      F.card ≤ Nval b B t m ∧ (m ∈ coverS b B t → ∀ P, ∃ ω ∈ F, ω ∈ Good m P) := by
    by_cases hm : m ∈ coverS b B t
    · have hmB : m ≤ B := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
      have hsub (P) : Good m P ⊆ maskSpace b B (ell b) m := by
        unfold Good; split
        · exact filter_subset _ _
        · exact Subset.rfl
      have hpr (P) : prval b B t m * ((maskSpace b B (ell b) m).card : ℝ) ≤
          ((Good m P).card : ℝ) := by
        unfold Good; split
        · assumption
        · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (prval_le_one _ _ _ _)
      obtain ⟨F, h₁, h₂, h₃⟩ := exists_mask_list (maskSpace_nonempty hmB heb) (Good m) hsub
        _ hpr (sampling_bound m)
      exact ⟨F, h₁, h₂, fun _ => h₃⟩
    · exact ⟨∅, empty_subset _, by simp, fun h => absurd h hm⟩
  choose F hsub hsize hhit using hF
  refine ⟨F, fun m _ h => maskSpace_exact (hsub m h), ?_, ?_⟩
  · intro P hP
    obtain ⟨m, hm, h⟩ := cover_key hb hB ht he P hP
    obtain ⟨ω, hω, hgood⟩ := hhit m hm P
    simp only [Good, h, ite_true] at hgood
    exact ⟨m, hm, ω, hω, (mem_filter.mp hgood).2⟩
  · exact fun m => (Nat.cast_le.mpr (hsize m)).trans
      (Nval_le_exp (by omega) hB (regime_hln hbB hB) m)

end

end SelectiveLookup.ReadPrice.Cutoff
