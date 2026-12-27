module

public import Basic
public import WeightedCross
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Elementary numerical estimates behind "First crossings and the finite bound":
the ratios `g_k`, the thresholds `t_k`, the profile coefficient `≤ 3.2 t_k`, the traffic
exponents, the output stage and the asymptotic consequences of the finite bound. -/

namespace AdaptiveSearch

open Finset

/-- `L = ln (20 d R^{3/2})`. -/
noncomputable def Lpar (d : ℕ) (R : ℝ) : ℝ := Real.log (20 * d * R ^ ((3 : ℝ) / 2))
/-- `g_k = 6L / (k ln (eL/k))`. -/
noncomputable def gfac (L : ℝ) (k : ℕ) : ℝ := 6 * L / (k * Real.log (Real.exp 1 * L / k))
/-- `G = ∏_{k=1}^n g_k`. -/
noncomputable def Gpar (L : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.Icc 1 n, gfac L k
/-- thresholds `t_k = a ∏_{i<k} g_i` (`k ≥ 1`), so `t_1 = a`, `t_{k+1} = g_k t_k`. -/
noncomputable def thr (a L : ℝ) (k : ℕ) : ℝ := a * Gpar L (k - 1)

/-! ### N1: the ratios -/

theorem log_eL_div {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Real.log (Real.exp 1 * L / x) = 1 + Real.log (L / x) := by
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hL hx).ne', Real.log_exp]

theorem one_le_log_eL {L x : ℝ} (hx : 0 < x) (hxL : x ≤ L) :
    1 ≤ Real.log (Real.exp 1 * L / x) := by
  rw [log_eL_div (hx.trans_le hxL) hx]
  have := Real.log_nonneg ((one_le_div hx).mpr hxL)
  linarith

theorem phi_le {L x : ℝ} (hx : 0 < x) (hxL : x ≤ L) :
    x * Real.log (Real.exp 1 * L / x) ≤ L := by
  have hL : 0 < L := hx.trans_le hxL
  rw [log_eL_div hL hx]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hL hx)
  have h2 : x * (1 + Real.log (L / x)) ≤ x * (L / x) :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  rwa [mul_div_cancel₀ _ hx.ne'] at h2

theorem phi_mono {L x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyL : y ≤ L) :
    x * Real.log (Real.exp 1 * L / x) ≤ y * Real.log (Real.exp 1 * L / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hL : 0 < L := hy.trans_le hyL
  rw [log_eL_div hL hx, log_eL_div hL hy]
  have h1 : Real.log (L / x) = Real.log (L / y) + Real.log (y / x) := by
    rw [← Real.log_mul (div_pos hL hy).ne' (div_pos hy hx).ne']
    congr 1; field_simp
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h3 : 0 ≤ Real.log (L / y) := Real.log_nonneg ((one_le_div hy).mpr hyL)
  have h4 : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left h2 hx.le
    rwa [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at this
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right hxy h3]

theorem gfac_ge_six {L : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ L) : 6 ≤ gfac L k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (k : ℝ) * Real.log (Real.exp 1 * L / k) :=
    mul_pos hk0 (by linarith [one_le_log_eL hk0 hkL])
  rw [gfac, le_div_iff₀ hpos]
  linarith [phi_le hk0 hkL]

theorem gfac_anti {L : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkL : ((k + 1 : ℕ) : ℝ) ≤ L) :
    gfac L (k + 1) ≤ gfac L k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hpos : 0 < (k : ℝ) * Real.log (Real.exp 1 * L / k) :=
    mul_pos hk0 (by linarith [one_le_log_eL hk0 (hkk.trans hkL)])
  unfold gfac
  exact div_le_div_of_nonneg_left (by linarith) hpos (phi_mono hk0 hkk hkL)

theorem gfac_anti_le {L : ℝ} {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkL : (k : ℝ) ≤ L) :
    gfac L k ≤ gfac L i := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact (gfac_anti (by omega) hkL).trans (ih (hkk.trans hkL))

theorem gfac_ge_six_of_mem {L : ℝ} {n i : ℕ} (hn : (n : ℝ) ≤ L) (hi : i ∈ Finset.Icc 1 n) :
    6 ≤ gfac L i := by
  rw [Finset.mem_Icc] at hi
  exact gfac_ge_six hi.1 ((Nat.cast_le.mpr hi.2).trans hn)

theorem Gpar_pos {L : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ L) : 0 < Gpar L n :=
  Finset.prod_pos fun i hi => by linarith [gfac_ge_six_of_mem hn hi]

theorem one_le_Gpar {L : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ L) : 1 ≤ Gpar L n := by
  have h := Finset.prod_le_prod₀ (s := Finset.Icc 1 n) (f := fun _ => (1 : ℝ)) (g := gfac L)
    (fun _ _ => zero_le_one) (fun i hi => by linarith [gfac_ge_six_of_mem hn hi])
  simpa [Gpar] using h

theorem Gpar_succ (L : ℝ) (n : ℕ) : Gpar L (n + 1) = Gpar L n * gfac L (n + 1) := by
  unfold Gpar
  rw [Finset.prod_Icc_succ_top (by omega)]

/-! ### N2: the profile coefficient -/

theorem profile_key {a b D tk q : ℝ} (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk)
    (hq : q ≤ 1 / 2) (hab : a ≤ q * b) (hD : D ≤ a ^ 2 * tk) :
    D / (tk * a) - D / (tk * b) ≤ q * (1 - q) * b := by
  have hba : 0 ≤ b - a := by nlinarith
  have hc : 0 ≤ (b - a) / (tk * a * b) := div_nonneg hba (by positivity)
  have e1 : D / (tk * a) - D / (tk * b) = D * ((b - a) / (tk * a * b)) := by field_simp
  have e2 : a ^ 2 * tk * ((b - a) / (tk * a * b)) = a * (b - a) / b := by field_simp
  have e3 : a * (b - a) / b ≤ q * (1 - q) * b := by
    rw [div_le_iff₀ hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by nlinarith : 0 ≤ (1 - q) * b - a)]
  rw [e1]
  exact (mul_le_mul_of_nonneg_right hD hc).trans (e2.le.trans e3)

theorem profile_abs {k : ℕ} (z Dc : ℕ → ℝ) (tk q : ℝ) (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (htk : 0 < tk) (hz : ∀ i, 1 ≤ i → i ≤ k → 0 < z i)
    (hzq : ∀ i, 1 ≤ i → i < k → z i ≤ q * z (i + 1)) (hzk : z k = 1)
    (hD0 : Dc 0 = 0) (hDm : ∀ i, i < k → Dc i ≤ Dc (i + 1))
    (hDt : ∀ i, 1 ≤ i → i ≤ k → Dc i ≤ z i ^ 2 * tk) {r : ℕ} (hr : r < k) :
    ∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) / (tk * z (ℓ + 1)) ≤ q + q ^ 2 ∧
      (1 - q) * (∑ ℓ ∈ Finset.range (r + 1), (if ℓ + 1 < k then tk * z (ℓ + 1) else 0) +
        (Dc (r + 1) - Dc r)) ≤ tk := by
  have hz1 : ∀ j i, 1 ≤ i → i + j = k → z i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i _ h; rw [Nat.add_zero] at h; rw [h, hzk]
    | succ j ih =>
      intro i hi h
      have h1 := hzq i hi (by omega)
      have h2 := ih (i + 1) (by omega) (by omega)
      nlinarith
  have hzle : ∀ i, 1 ≤ i → i ≤ k → z i ≤ 1 := fun i hi hik => hz1 (k - i) i hi (by omega)
  have hD : ∀ i, i ≤ k → 0 ≤ Dc i := by
    intro i
    induction i with
    | zero => intro _; rw [hD0]
    | succ i ih => intro h; exact (ih (by omega)).trans (hDm i (by omega))
  constructor
  · have hB : ∀ r, 1 ≤ r → r < k →
        ∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) / (tk * z (ℓ + 1)) ≤
          Dc r / (tk * z r) + q * z r := by
      intro r hr1
      induction r, hr1 using Nat.le_induction with
      | base =>
        intro h1
        have := hz 1 le_rfl (by omega)
        rw [Finset.sum_range_one, hD0, sub_zero]
        nlinarith
      | succ r hr1 ih =>
        intro hrk
        have ih' := ih (by omega)
        have ha := hz r hr1 (by omega)
        have hb := hz (r + 1) (by omega) (by omega)
        have hab := hzq r hr1 (by omega)
        have key := profile_key ha hb htk hq hab (hDt r hr1 (by omega))
        rw [Finset.sum_range_succ, sub_div]
        nlinarith [mul_le_mul_of_nonneg_left hab hq0.le]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · have h1 := hB r hpos hr
      have ha := hz r hpos hr.le
      have hDr := hDt r hpos hr.le
      have h2 : Dc r / (tk * z r) ≤ z r := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h3 := hzq r hpos hr
      have h4 := hzle (r + 1) (by omega) (by omega)
      nlinarith
  · have hC : ∀ n, n < k →
        (1 - q) * ∑ ℓ ∈ Finset.range n, (if ℓ + 1 < k then tk * z (ℓ + 1) else 0) ≤
          q * (tk * z (n + 1)) := by
      intro n
      induction n with
      | zero =>
        intro h
        have := hz 1 le_rfl (by omega)
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
        positivity
      | succ n ih =>
        intro h
        have ih' := ih (by omega)
        have h1 : n + 1 < k := h
        have h2 := hzq (n + 1) (by omega) h1
        have hzn := hz (n + 1) (by omega) (by omega)
        rw [Finset.sum_range_succ]
        simp only [h1, ↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left h2 htk.le]
    have hload : Dc (r + 1) - Dc r ≤ tk := by
      have h1 := hDt (r + 1) (by omega) (by omega)
      have h2 := hzle (r + 1) (by omega) (by omega)
      have h2' := hz (r + 1) (by omega) (by omega)
      have h3 := hD r hr.le
      have h4 : z (r + 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 htk.le]
    have hsum : (1 - q) * ∑ ℓ ∈ Finset.range (r + 1),
        (if ℓ + 1 < k then tk * z (ℓ + 1) else 0) ≤ q * tk := by
      by_cases h : r + 1 < k
      · have h1 := hC (r + 1) h
        have h2 := hzle (r + 1 + 1) (by omega) (by omega)
        nlinarith [mul_pos hq0 htk]
      · have hrk : r + 1 = k := by omega
        have h1 := hC r hr
        rw [hrk, hzk] at h1
        rw [Finset.sum_range_succ]
        simp only [h, ↓reduceIte, add_zero]
        linarith
    nlinarith [mul_le_mul_of_nonneg_left hload (by linarith : (0 : ℝ) ≤ 1 - q)]

theorem exp_575_le : Real.exp 0.575 ≤ 1.78 := by
  have h := Real.exp_bound' (x := 0.575) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem profile_coeff_le {k : ℕ} (hk : 1 ≤ k) (t Dc : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ i → i ≤ k → 0 < t i) (ht6 : ∀ i, 1 ≤ i → i < k → 6 * t i ≤ t (i + 1))
    (hD0 : Dc 0 = 0) (hDm : ∀ i, i < k → Dc i ≤ Dc (i + 1)) (hDt : ∀ i, 1 ≤ i → i ≤ k → Dc i ≤ t i)
    {r : ℕ} (hr : r < k) :
    Real.exp (∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) /
        (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0)) *
      (∑ ℓ ∈ Finset.range (r + 1), (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) +
        (Dc (r + 1) - Dc r))
      ≤ 3.2 * t k := by
  have htk := ht k hk le_rfl
  have hq2 : Real.sqrt (1 / 6) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 < Real.sqrt (1 / 6) := Real.sqrt_pos.mpr (by norm_num)
  have hqle : Real.sqrt (1 / 6) ≤ 0.4083 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hz : ∀ i, 1 ≤ i → i ≤ k → 0 < Real.sqrt (t i / t k) :=
    fun i hi hik => Real.sqrt_pos.mpr (div_pos (ht i hi hik) htk)
  have hzq : ∀ i, 1 ≤ i → i < k →
      Real.sqrt (t i / t k) ≤ Real.sqrt (1 / 6) * Real.sqrt (t (i + 1) / t k) := by
    intro i hi hik
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have h6 := ht6 i hi hik
    rw [div_le_iff₀ htk]
    have e : 1 / 6 * (t (i + 1) / t k) * t k = 1 / 6 * t (i + 1) := by field_simp
    linarith
  have hzk : Real.sqrt (t k / t k) = 1 := by rw [div_self htk.ne', Real.sqrt_one]
  have hDt' : ∀ i, 1 ≤ i → i ≤ k → Dc i ≤ Real.sqrt (t i / t k) ^ 2 * t k := by
    intro i hi hik
    rw [Real.sq_sqrt (div_nonneg (ht i hi hik).le htk.le), div_mul_cancel₀ _ htk.ne']
    exact hDt i hi hik
  have hδ : ∀ ℓ, Real.sqrt (t (ℓ + 1) * t k) = t k * Real.sqrt (t (ℓ + 1) / t k) := by
    intro ℓ
    have e : t (ℓ + 1) * t k = t k ^ 2 * (t (ℓ + 1) / t k) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htk.le]
  obtain ⟨h1, h2⟩ := profile_abs (fun i => Real.sqrt (t i / t k)) Dc (t k) (Real.sqrt (1 / 6))
    hq0 (by linarith) htk hz hzq hzk hD0 hDm hDt' hr
  have e1 : ∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) /
        (if ℓ + 1 < k then Real.sqrt (t (ℓ + 1) * t k) else 0) =
      ∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) / (t k * Real.sqrt (t (ℓ + 1) / t k)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have h : ℓ + 1 < k := by have := Finset.mem_range.mp hℓ; omega
    simp only [h, ↓reduceIte, hδ]
  rw [e1]
  simp only [hδ]
  generalize ∑ ℓ ∈ Finset.range r, (Dc (ℓ + 1) - Dc ℓ) / (t k * Real.sqrt (t (ℓ + 1) / t k)) = E
    at h1 ⊢
  generalize ∑ ℓ ∈ Finset.range (r + 1),
      (if ℓ + 1 < k then t k * Real.sqrt (t (ℓ + 1) / t k) else 0) + (Dc (r + 1) - Dc r) = Y
    at h2 ⊢
  have hexp : Real.exp E ≤ 1.78 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_575_le
  have hE0 := Real.exp_pos E
  rcases le_total Y 0 with hY | hY
  · nlinarith [mul_nonneg hE0.le (neg_nonneg.mpr hY)]
  · have h3 : 0.5917 * Y ≤ t k := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hexp hY]

/-! ### N3: thresholds and traffic exponents -/

theorem thr_succ {a L : ℝ} {k : ℕ} (hk : 1 ≤ k) : thr a L (k + 1) = gfac L k * thr a L k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [thr, Nat.add_sub_cancel, Gpar_succ]
  ring

theorem thr_pos' {a L : ℝ} {k : ℕ} (ha : 0 < a) (h : ((k - 1 : ℕ) : ℝ) ≤ L) : 0 < thr a L k :=
  mul_pos ha (Gpar_pos h)

theorem le_thr {a L : ℝ} {k : ℕ} (ha : 0 < a) (h : ((k - 1 : ℕ) : ℝ) ≤ L) : a ≤ thr a L k := by
  have := mul_le_mul_of_nonneg_left (one_le_Gpar h) ha.le
  simpa [thr] using this

theorem thr_pos {L a : ℝ} {k n : ℕ} (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n) (hnL : (n : ℝ) ≤ L) :
    0 < thr a L k := by
  have _ := hk
  exact thr_pos' ha ((Nat.cast_le.mpr (by omega : k - 1 ≤ n)).trans hnL)

theorem six_thr_le {L a : ℝ} {k n : ℕ} (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnL : (n : ℝ) ≤ L) : 6 * thr a L k ≤ thr a L (k + 1) := by
  rw [thr_succ hk]
  exact mul_le_mul_of_nonneg_right (gfac_ge_six hk ((Nat.cast_le.mpr hkn).trans hnL))
    (thr_pos ha hk hkn hnL).le

theorem thr_gap {L a : ℝ} {k n : ℕ} (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnL : (n : ℝ) ≤ L) : 3.2 * thr a L k ≤ thr a L (k + 1) - a := by
  have h6 := six_thr_le ha hk hkn hnL
  have h1 := le_thr (k := k) ha ((Nat.cast_le.mpr (by omega : k - 1 ≤ n)).trans hnL)
  linarith

theorem log_Gpar_ge {L : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ L) :
    (k : ℝ) * Real.log (gfac L k) ≤ Real.log (Gpar L k) := by
  have hg : 0 < gfac L k := by linarith [gfac_ge_six hk hkL]
  have h := Finset.prod_le_prod₀ (s := Finset.Icc 1 k) (f := fun _ => gfac L k) (g := gfac L)
    (fun _ _ => hg.le) (fun i hi => by
      rw [Finset.mem_Icc] at hi
      exact gfac_anti_le hi.1 hi.2 hkL)
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos hg k) h

theorem log_gfac_ge {L : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ L) :
    Real.log (Real.exp 1 * L / k) * (1 - Real.exp 1 / 6) ≤ Real.log (gfac L k) - 1 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := hk0.trans_le hkL
  have hy1 := one_le_log_eL hk0 hkL
  have hyeq := log_eL_div hL hk0
  have he := Real.exp_pos 1
  generalize Real.log (Real.exp 1 * L / k) = y at hy1 hyeq ⊢
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (gfac L k) = Real.log 6 + Real.log (L / k) - Real.log y := by
    have : gfac L k = 6 * (L / k) / y := by
      unfold gfac
      rw [show Real.log (Real.exp 1 * L / k) = y from by rw [log_eL_div hL hk0, hyeq]]
      field_simp
    rw [this, Real.log_div (by positivity) hy0.ne', Real.log_mul (by norm_num) (by positivity)]
  have h2 : Real.log y ≤ Real.log 6 - 1 + (Real.exp 1 * y / 6 - 1) := by
    have e : y = 6 / Real.exp 1 * (Real.exp 1 * y / 6) := by field_simp
    have h3 := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 * y / 6 by positivity)
    have h4 : Real.log (6 / Real.exp 1 * (Real.exp 1 * y / 6)) =
        Real.log 6 - 1 + Real.log (Real.exp 1 * y / 6) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) he.ne',
        Real.log_exp]
    rw [← e] at h4
    linarith
  rw [h1]
  linarith

theorem psi_thr_ge {L a : ℝ} {k n : ℕ} (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnL : (n : ℝ) ≤ L) : 3.2 * L * thr a L k ≤ psi (thr a L (k + 1)) a := by
  have hkL : (k : ℝ) ≤ L := (Nat.cast_le.mpr hkn).trans hnL
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := hk0.trans_le hkL
  have ht := thr_pos ha hk hkn hnL
  have hg6 := gfac_ge_six hk hkL
  have hy1 := one_le_log_eL hk0 hkL
  have h3 := log_gfac_ge hk hkL
  have hlogG := log_Gpar_ge hk hkL
  have hsa : thr a L (k + 1) / a = Gpar L k := by
    simp only [thr, Nat.add_sub_cancel]
    field_simp
  have hgdef : gfac L k = 6 * L / (k * Real.log (Real.exp 1 * L / k)) := rfl
  unfold psi
  rw [hsa, thr_succ hk]
  generalize Real.log (Real.exp 1 * L / k) = y at hy1 h3 hgdef
  have h4 : gfac L k * k * y = 6 * L := by
    have : y ≠ 0 := by linarith
    rw [hgdef]; field_simp
  generalize gfac L k = g at hg6 h3 hlogG h4 ⊢
  generalize thr a L k = t at ht ⊢
  generalize Real.log (Gpar L k) = lG at hlogG ⊢
  generalize Real.log g = lg at h3 hlogG
  have hs : 0 < g * t := mul_pos (by linarith) ht
  have he := Real.exp_one_lt_d9
  have e1 : g * t * (k * lg) ≤ g * t * lG := mul_le_mul_of_nonneg_left hlogG hs.le
  have e2 : g * t * k * (y * (1 - Real.exp 1 / 6)) ≤ g * t * k * (lg - 1) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e3 : g * t * k * (y * (1 - Real.exp 1 / 6)) = t * (6 * L) * (1 - Real.exp 1 / 6) := by
    rw [← h4]; ring
  have e4 : 0 ≤ g * t * (k - 1) := mul_nonneg hs.le (by linarith)
  have e5 : 0 < L * t := mul_pos hL ht
  nlinarith

/-! ### N4: the output stage -/

theorem psi_out_ge {α R T L G : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hR : 1 ≤ R) (h16 : 16 ≤ α * R)
    (hT : 0 < T) (hG : 0 < G) (hL : 3 / 2 * Real.log R ≤ L) (hL0 : 0 < L)
    (hTlt : T < α * R * Real.log (α * R / (4 * Real.exp 1)) / (25.6 * L * G)) :
    3.2 * L * (4 * T / R * G) ≤ psi (α / 2) (2 / R) := by
  have _ := hα1
  have _ := hL
  have _ := hT
  have _ := h16
  have hR0 : 0 < R := by linarith
  have he := Real.exp_pos 1
  have hlog : Real.log (α / 2 / (2 / R)) = Real.log (α * R / (4 * Real.exp 1)) + 1 := by
    have : α / 2 / (2 / R) = α * R / (4 * Real.exp 1) * Real.exp 1 := by field_simp; ring
    rw [this, Real.log_mul (by positivity) he.ne', Real.log_exp]
  unfold psi
  rw [hlog]
  rw [lt_div_iff₀ (by positivity)] at hTlt
  have h2 : 0 < 2 / R := by positivity
  have e : 3.2 * L * (4 * T / R * G) = (T * (25.6 * L * G)) / (2 * R) := by field_simp; ring
  have e2 : T * (25.6 * L * G) / (2 * R) ≤
      α * R * Real.log (α * R / (4 * Real.exp 1)) / (2 * R) :=
    div_le_div_of_nonneg_right hTlt.le (by positivity)
  have e3 : α * R * Real.log (α * R / (4 * Real.exp 1)) / (2 * R) =
      α / 2 * Real.log (α * R / (4 * Real.exp 1)) := by field_simp
  rw [e]
  linarith

theorem out_gap {α R T L G : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hR : 1 ≤ R) (h16 : 16 ≤ α * R)
    (hT : 0 < T) (hG : 0 < G) (hL : 3 / 2 * Real.log R ≤ L) (hL0 : 0 < L)
    (hTlt : T < α * R * Real.log (α * R / (4 * Real.exp 1)) / (25.6 * L * G)) :
    3.2 * (4 * T / R * G) ≤ α / 2 - 2 / R := by
  have _ := hT
  have hR0 : 0 < R := by linarith
  have he := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlogle : Real.log (α * R / (4 * Real.exp 1)) ≤ Real.log R := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at hTlt
  have e : 3.2 * (4 * T / R * G) = (T * (25.6 * L * G)) / (2 * R * L) := by field_simp; ring
  have e2 : T * (25.6 * L * G) / (2 * R * L) ≤
      α * R * Real.log (α * R / (4 * Real.exp 1)) / (2 * R * L) :=
    div_le_div_of_nonneg_right hTlt.le (by positivity)
  have e3 : α * R * Real.log (α * R / (4 * Real.exp 1)) / (2 * R * L) =
      α / 2 * (Real.log (α * R / (4 * Real.exp 1)) / L) := by field_simp
  have e4 : Real.log (α * R / (4 * Real.exp 1)) / L ≤ 2 / 3 := by
    rw [div_le_iff₀ hL0]; linarith
  have e5 : 2 / R ≤ α / 8 := by
    rw [div_le_iff₀ hR0]; linarith
  have e6 := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ α / 2)
  rw [e]
  linarith

theorem Lpar_eq {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    Lpar d R = Real.log 20 + Real.log d + 3 / 2 * Real.log R := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  unfold Lpar
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0.ne',
    Real.log_rpow hR]

theorem Lpar_ge {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    3 / 2 * Real.log R ≤ Lpar d R ∧ 0 < Lpar d R := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR
  rw [Lpar_eq hd (by linarith)]
  constructor <;> linarith

theorem union_cost {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    (d : ℝ) * R * Real.exp (-(Lpar d R)) = 1 / (20 * Real.sqrt R) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hR0 : 0 < R := by linarith
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hpow : R ^ ((3 : ℝ) / 2) = R * Real.sqrt R := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hR0,
      Real.rpow_one]
  unfold Lpar
  rw [Real.exp_neg, Real.exp_log (by positivity), hpow]
  field_simp

/-! ### N5: asymptotic consequences of the finite bound -/

/-- The finite bound of Theorem 1 (with `n = d - 1`). -/
noncomputable def finiteBound (α R : ℝ) (d : ℕ) : ℝ :=
  min (α * R / 8192)
    (α * R * Real.log (α * R / (4 * Real.exp 1)) /
      (25.6 * Lpar d R * Gpar (Lpar d R) (d - 1)))

theorem prod_Icc_cast_eq_factorial (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, (k : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    push_cast
    ring

theorem div_exp_pow_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h2 := Real.pow_div_factorial_le_exp (x := n) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [div_le_iff₀ hf] at h2
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n), Real.exp_one_pow]
  linarith

theorem inv_Gpar_ge {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnL : (n : ℝ) ≤ L) :
    (n * Real.log (Real.exp 1 * L / n) / (6 * Real.exp 1 * L)) ^ n ≤ 1 / Gpar L n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := hn0.trans_le hnL
  have he := Real.exp_pos 1
  have hy1 := one_le_log_eL hn0 hnL
  have hfac : ∀ k ∈ Finset.Icc 1 n,
      (k : ℝ) * (Real.log (Real.exp 1 * L / n) / (6 * L)) ≤ (gfac L k)⁻¹ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk.2
    have hyk : Real.log (Real.exp 1 * L / n) ≤ Real.log (Real.exp 1 * L / k) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hk0 hkn)
    unfold gfac
    rw [inv_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyk hk0.le) (by positivity)
  generalize Real.log (Real.exp 1 * L / n) = y at hy1 hfac ⊢
  have hc : 0 ≤ y / (6 * L) := div_nonneg (by linarith) (by linarith)
  have h1 := Finset.prod_le_prod₀ (s := Finset.Icc 1 n) (f := fun k : ℕ => (k : ℝ) * (y / (6 * L)))
    (g := fun k => (gfac L k)⁻¹) (fun k _ => mul_nonneg (Nat.cast_nonneg k) hc) hfac
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    prod_Icc_cast_eq_factorial, Finset.prod_inv_distrib] at h1
  calc (n * y / (6 * Real.exp 1 * L)) ^ n = ((n : ℝ) / Real.exp 1) ^ n * (y / (6 * L)) ^ n := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (n.factorial : ℝ) * (y / (6 * L)) ^ n :=
        mul_le_mul_of_nonneg_right (div_exp_pow_le_factorial n) (pow_nonneg hc n)
    _ ≤ 1 / Gpar L n := by rw [one_div]; exact h1

theorem log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hx)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith

theorem finiteBound_core {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {R : ℝ} (hR : 0 < R)
    (hlog : 39 + 2 * Real.log (4 * Real.exp 1 / α) ≤ Real.log R) {d : ℕ} (hd : 1 ≤ d)
    (hdL : (d : ℝ) - 1 ≤ Lpar d R) :
    Lpar d R ≤ 4 * Real.log R ∧
      α / 8192 * R / Gpar (Lpar d R) (d - 1) ≤ finiteBound α R d := by
  have he := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlα : 0 ≤ Real.log (4 * Real.exp 1 / α) :=
    Real.log_nonneg (by rw [one_le_div hα]; linarith)
  have hlR : 39 ≤ Real.log R := by linarith
  have hR1 : 1 ≤ R := by
    by_contra h
    have := Real.log_neg hR (not_le.mp h)
    linarith
  obtain ⟨-, hL0⟩ := Lpar_ge hd hR1
  have hLeq := Lpar_eq hd hR
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogd := log_le_half hd0
  have h20 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)
  have hL4 : Lpar d R ≤ 4 * Real.log R := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by push_cast [Nat.cast_sub hd]; ring
  have hG1 : 1 ≤ Gpar (Lpar d R) (d - 1) := one_le_Gpar (by rw [hcast]; exact hdL)
  have hlg : Real.log (α * R / (4 * Real.exp 1)) =
      Real.log R - Real.log (4 * Real.exp 1 / α) := by
    rw [show α * R / (4 * Real.exp 1) = R / (4 * Real.exp 1 / α) by field_simp,
      Real.log_div hR.ne' (by positivity)]
  refine ⟨hL4, ?_⟩
  unfold finiteBound
  generalize Lpar d R = L at hL0 hL4 hG1 ⊢
  generalize Gpar L (d - 1) = G at hG1 ⊢
  have hG0 : 0 < G := by linarith
  rw [le_min_iff]
  constructor
  · rw [div_le_iff₀ hG0]
    nlinarith [mul_pos hα hR]
  · rw [div_le_div_iff₀ hG0 (by positivity)]
    have hkey : 25.6 * L / 8192 ≤ Real.log (α * R / (4 * Real.exp 1)) := by
      rw [hlg]; linarith
    have h := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ α * R * G)
    calc α / 8192 * R * (25.6 * L * G) = α * R * G * (25.6 * L / 8192) := by ring
      _ ≤ α * R * G * Real.log (α * R / (4 * Real.exp 1)) := h
      _ = α * R * Real.log (α * R / (4 * Real.exp 1)) * G := by ring

theorem finiteBound_ge_div_G : ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c > 0, ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ d : ℕ, 1 ≤ d → ((d : ℝ) - 1 ≤ Lpar d R) →
      c * R / Gpar (Lpar d R) (d - 1) ≤ finiteBound α R d := by
  intro α hα hα1
  refine ⟨α / 8192, by positivity, Real.exp (39 + 2 * Real.log (4 * Real.exp 1 / α)), ?_⟩
  intro R hR d hd hdL
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  exact (finiteBound_core hα hα1 hR0 ((Real.le_log_iff_exp_le hR0).mpr hR) hd hdL).2

theorem log_le_div_add {X s : ℝ} (hX : 0 < X) (hs : 0 < s) : Real.log X ≤ X / s + s := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hX hs)
  have h2 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_div hX.ne' hs.ne'] at h1
  linarith

/-- `G ≤ R^{ε/2}` when the depth is a small multiple of `ln R`. -/
theorem Gpar_le_exp {ε η L lR : ℝ} {n : ℕ} (hε : 0 < ε) (hη : η ≤ ε ^ 2 / 1152)
    (hlR : 0 ≤ lR) (hL4 : L ≤ 4 * lR) (hnL : (n : ℝ) ≤ L) (hnη : (n : ℝ) ≤ η * lR) :
    Gpar L n ≤ Real.exp (ε / 2 * lR) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : Gpar L 0 = 1 := by simp [Gpar]
    rw [this]
    exact Real.one_le_exp (by positivity)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 0 < L := hn0.trans_le hnL
  have he := Real.exp_pos 1
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hy1 := one_le_log_eL hn0 hnL
  have hinv := inv_Gpar_ge hn hnL
  have hG := Gpar_pos hnL
  have hX : 0 < 6 * Real.exp 1 * L / n := by positivity
  have hP : (1 / (6 * Real.exp 1 * L / n)) ^ n ≤ 1 / Gpar L n := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ n) hinv
    rw [one_div_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hGle : Gpar L n ≤ (6 * Real.exp 1 * L / n) ^ n := by
    rw [one_div_pow, one_div, one_div] at hP
    exact (inv_le_inv₀ (pow_pos hX n) hG).mp hP
  refine hGle.trans ?_
  have hs : (0 : ℝ) < 288 / ε := by positivity
  have hlog := log_le_div_add hX hs
  have e1 : (n : ℝ) * (6 * Real.exp 1 * L / n / (288 / ε)) = Real.exp 1 * L * ε / 48 := by
    field_simp; ring
  have e2 : Real.exp 1 * L ≤ 12 * lR := by nlinarith
  have e3 : (n : ℝ) * (288 / ε) ≤ ε / 4 * lR := by
    have h1 : (n : ℝ) ≤ ε ^ 2 / 1152 * lR := hnη.trans (mul_le_mul_of_nonneg_right hη hlR)
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    have h3 : ε ^ 2 / 1152 * lR * (288 / ε) = ε / 4 * lR := by field_simp; ring
    linarith
  have e4 : (n : ℝ) * Real.log (6 * Real.exp 1 * L / n) ≤ ε / 2 * lR := by
    have h1 := mul_le_mul_of_nonneg_left hlog hn0.le
    rw [mul_add, e1] at h1
    have h2 : Real.exp 1 * L * ε / 48 ≤ 12 * lR * ε / 48 := by
      have := mul_le_mul_of_nonneg_right e2 hε.le
      linarith
    linarith
  calc (6 * Real.exp 1 * L / n) ^ n = Real.exp (n * Real.log (6 * Real.exp 1 * L / n)) := by
        rw [Real.exp_nat_mul, Real.exp_log hX]
    _ ≤ Real.exp (ε / 2 * lR) := Real.exp_le_exp.mpr e4

theorem finiteBound_ge_rpow : ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∃ R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → ∀ d : ℕ, 1 ≤ d → ((d : ℝ) - 1 ≤ η * Real.log R) →
      ((d : ℝ) - 1 ≤ Lpar d R) ∧ R ^ (1 - ε) ≤ finiteBound α R d := by
  intro α hα hα1 ε hε
  refine ⟨min (3 / 2) (ε ^ 2 / 1152), lt_min (by norm_num) (by positivity),
    Real.exp (39 + 2 * Real.log (4 * Real.exp 1 / α) + 2 / ε * Real.log (8192 / α)), ?_⟩
  intro R hR d hd hdη
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  have hlogR := (Real.le_log_iff_exp_le hR0).mpr hR
  have he := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlα : 0 ≤ Real.log (4 * Real.exp 1 / α) :=
    Real.log_nonneg (by rw [one_le_div hα]; linarith)
  have hlc : 0 ≤ Real.log (8192 / α) :=
    Real.log_nonneg (by rw [one_le_div hα]; linarith)
  have hlc' : 0 ≤ 2 / ε * Real.log (8192 / α) := mul_nonneg (by positivity) hlc
  have hlR : 0 ≤ Real.log R := by linarith
  have hR1 : 1 ≤ R := by
    by_contra h
    have := Real.log_neg hR0 (not_le.mp h)
    linarith
  obtain ⟨hL32, -⟩ := Lpar_ge hd hR1
  have hη32 : min (3 / 2) (ε ^ 2 / 1152) ≤ 3 / 2 := min_le_left _ _
  have hηε : min (3 / 2) (ε ^ 2 / 1152) ≤ ε ^ 2 / 1152 := min_le_right _ _
  have hdL : (d : ℝ) - 1 ≤ Lpar d R :=
    (hdη.trans (mul_le_mul_of_nonneg_right hη32 hlR)).trans hL32
  obtain ⟨hL4, hfb⟩ := finiteBound_core hα hα1 hR0 (by linarith) hd hdL
  refine ⟨hdL, le_trans ?_ hfb⟩
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by push_cast [Nat.cast_sub hd]; ring
  have hGle := Gpar_le_exp (n := d - 1) hε hηε hlR hL4 (by rw [hcast]; exact hdL)
    (by rw [hcast]; exact hdη)
  have hG0 : 0 < Gpar (Lpar d R) (d - 1) := Gpar_pos (by rw [hcast]; exact hdL)
  generalize Gpar (Lpar d R) (d - 1) = G at hGle hG0 ⊢
  have h1 : α / 8192 * R / Real.exp (ε / 2 * Real.log R) ≤ α / 8192 * R / G :=
    div_le_div_of_nonneg_left (by positivity) hG0 hGle
  refine le_trans ?_ h1
  have h2 : α / 8192 * R / Real.exp (ε / 2 * Real.log R) =
      Real.exp (Real.log (α / 8192) + Real.log R - ε / 2 * Real.log R) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hR0]
  rw [h2, Real.rpow_def_of_pos hR0]
  apply Real.exp_le_exp.mpr
  have h3 : Real.log (α / 8192) = -Real.log (8192 / α) := by
    rw [Real.log_div hα.ne' (by norm_num), Real.log_div (by norm_num) hα.ne']; ring
  have h4 : Real.log (8192 / α) ≤ ε / 2 * Real.log R := by
    have h5 : 2 / ε * Real.log (8192 / α) ≤ Real.log R := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ε / 2)
    have h7 : ε / 2 * (2 / ε * Real.log (8192 / α)) = Real.log (8192 / α) := by field_simp
    linarith
  rw [h3]
  linarith

end AdaptiveSearch
