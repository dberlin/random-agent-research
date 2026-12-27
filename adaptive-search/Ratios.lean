module

public import Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The ratio sequence of Theorem 4

For `M > 0` the paper defines `U_0 = 1`, positive ratios `r_k` and `U_k = r_k U_{k-1}` with
`r_k (ln U_k - 1) = M`, `ln U_k > 1`.  With `H_k = ln U_k - 1` this reads `H_0 = -1`,
`H_k + ln H_k = H_{k-1} + ln M`, `H_k > 0`, `r_k = M / H_k`.

This file is pure real analysis: existence/uniqueness of the sequence, the bound
`H_k ≤ k ln(eM/k)`, monotonicity, the first ratio, and the fixed-depth expansion.
-/

@[expose] public section

namespace AdaptiveSearch

open Finset

/-! ## The solution of `h + log h = c` -/

theorem hsol_exists (c : ℝ) : ∃ h : ℝ, 0 < h ∧ h + Real.log h = c := by
  have ha0 : 0 < min 1 (Real.exp (c - 1)) := lt_min one_pos (Real.exp_pos _)
  have ha1 : min 1 (Real.exp (c - 1)) ≤ 1 := min_le_left _ _
  have hb1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have hab : min 1 (Real.exp (c - 1)) ≤ max 1 c := ha1.trans hb1
  have hfa : min 1 (Real.exp (c - 1)) + Real.log (min 1 (Real.exp (c - 1))) ≤ c := by
    have h1 : Real.log (min 1 (Real.exp (c - 1))) ≤ c - 1 := by
      have := Real.log_le_log ha0 (min_le_right 1 (Real.exp (c - 1)))
      rwa [Real.log_exp] at this
    linarith
  have hfb : c ≤ max 1 c + Real.log (max 1 c) := by
    have h1 : 0 ≤ Real.log (max 1 c) := Real.log_nonneg hb1
    have h2 : c ≤ max 1 c := le_max_right _ _
    linarith
  have hcont : ContinuousOn (fun h : ℝ => h + Real.log h)
      (Set.Icc (min 1 (Real.exp (c - 1))) (max 1 c)) := by
    refine continuousOn_id.add (Real.continuousOn_log.mono ?_)
    intro x hx
    have : 0 < x := lt_of_lt_of_le ha0 hx.1
    simpa using this.ne'
  obtain ⟨h, hh, hc⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  exact ⟨h, lt_of_lt_of_le ha0 hh.1, hc⟩

/-- the unique `h > 0` with `h + log h = c` -/
noncomputable def hsol (c : ℝ) : ℝ := Classical.choose (hsol_exists c)

theorem hsol_pos (c : ℝ) : 0 < hsol c := (Classical.choose_spec (hsol_exists c)).1

theorem hsol_spec (c : ℝ) : hsol c + Real.log (hsol c) = c :=
  (Classical.choose_spec (hsol_exists c)).2

/-- `hsol c ≤ h` as soon as `c ≤ h + log h`. -/
theorem hsol_le {c h : ℝ} (hh : 0 < h) (hc : c ≤ h + Real.log h) : hsol c ≤ h := by
  by_contra hcon
  have hlt : h < hsol c := lt_of_not_ge hcon
  have h1 := Real.log_lt_log hh hlt
  have h2 := hsol_spec c
  linarith

/-- `h ≤ hsol c` as soon as `h + log h ≤ c`. -/
theorem le_hsol {c h : ℝ} (hc : h + Real.log h ≤ c) : h ≤ hsol c := by
  by_contra hcon
  have hlt : hsol c < h := lt_of_not_ge hcon
  have h1 := Real.log_lt_log (hsol_pos c) hlt
  have h2 := hsol_spec c
  linarith

theorem hsol_lt {c h : ℝ} (hh : 0 < h) (hc : c < h + Real.log h) : hsol c < h := by
  by_contra hcon
  have hle : h ≤ hsol c := not_lt.mp hcon
  have h1 := Real.log_le_log hh hle
  have h2 := hsol_spec c
  linarith

theorem lt_hsol {c h : ℝ} (hc : h + Real.log h < c) : h < hsol c := by
  by_contra hcon
  have hle : hsol c ≤ h := not_lt.mp hcon
  have h1 := Real.log_le_log (hsol_pos c) hle
  have h2 := hsol_spec c
  linarith

theorem hsol_unique {c h : ℝ} (hh : 0 < h) (hc : h + Real.log h = c) : h = hsol c :=
  le_antisymm (le_hsol hc.le) (hsol_le hh hc.ge)

theorem hsol_strictMono : StrictMono hsol := fun c _ hcd =>
  lt_hsol (by rw [hsol_spec]; exact hcd)

theorem hsol_mono : Monotone hsol := hsol_strictMono.monotone

/-- `hsol c ≤ c` for `c ≥ 1`. -/
theorem hsol_le_self {c : ℝ} (hc : 1 ≤ c) : hsol c ≤ c :=
  hsol_le (by linarith) (by have := Real.log_nonneg hc; linarith)

/-- `hsol 1 = 1`. -/
theorem hsol_one : hsol 1 = 1 := (hsol_unique one_pos (by simp)).symm

/-- `1 ≤ hsol c` for `c ≥ 1`. -/
theorem one_le_hsol {c : ℝ} (hc : 1 ≤ c) : 1 ≤ hsol c := le_hsol (by simpa using hc)

/-! ## The sequences -/

/-- `H_k` -/
noncomputable def Hseq (M : ℝ) : ℕ → ℝ
  | 0 => -1
  | k + 1 => hsol (Hseq M k + Real.log M)

/-- `r_k = M / H_k` -/
noncomputable def rseq (M : ℝ) (k : ℕ) : ℝ := M / Hseq M k

/-- `U_k = exp (H_k + 1)` -/
noncomputable def Useq (M : ℝ) (k : ℕ) : ℝ := Real.exp (Hseq M k + 1)

@[simp] theorem Hseq_zero (M : ℝ) : Hseq M 0 = -1 := rfl

theorem Hseq_succ (M : ℝ) (k : ℕ) : Hseq M (k + 1) = hsol (Hseq M k + Real.log M) := rfl

theorem Hseq_succ_pos (M : ℝ) (k : ℕ) : 0 < Hseq M (k + 1) := hsol_pos _

theorem Hseq_pos (M : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < Hseq M k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Hseq_succ_pos M j

/-- The defining equation `H_{k+1} + ln H_{k+1} = H_k + ln M`. -/
theorem Hseq_succ_spec (M : ℝ) (k : ℕ) :
    Hseq M (k + 1) + Real.log (Hseq M (k + 1)) = Hseq M k + Real.log M := hsol_spec _

theorem Hseq_spec (M : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Hseq M k + Real.log (Hseq M k) = Hseq M (k - 1) + Real.log M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Hseq_succ_spec M j

/-! ## R1: the defining relations of the paper, and uniqueness -/

theorem Useq_zero (M : ℝ) : Useq M 0 = 1 := by simp [Useq]

theorem Useq_pos (M : ℝ) (k : ℕ) : 0 < Useq M k := Real.exp_pos _

theorem log_Useq (M : ℝ) (k : ℕ) : Real.log (Useq M k) = Hseq M k + 1 := Real.log_exp _

theorem rseq_pos {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 1 ≤ k) : 0 < rseq M k :=
  div_pos hM (Hseq_pos M hk)

theorem Useq_succ {M : ℝ} (hM : 0 < M) (k : ℕ) :
    Useq M (k + 1) = rseq M (k + 1) * Useq M k := by
  have hp := Hseq_succ_pos M k
  have hs := Hseq_succ_spec M k
  unfold Useq rseq
  have e : Hseq M k + 1
      = (Hseq M (k + 1) + 1) + Real.log (Hseq M (k + 1)) - Real.log M := by linarith
  rw [e, Real.exp_sub, Real.exp_add (Hseq M (k + 1) + 1), Real.exp_log hp, Real.exp_log hM]
  field_simp

theorem Useq_eq_rseq_mul {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 1 ≤ k) :
    Useq M k = rseq M k * Useq M (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Useq_succ hM j

theorem rseq_mul_log_Useq_sub_one (M : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    rseq M k * (Real.log (Useq M k) - 1) = M := by
  have hp := (Hseq_pos M hk).ne'
  rw [log_Useq, rseq, add_sub_cancel_right]
  exact div_mul_cancel₀ _ hp

theorem one_lt_log_Useq (M : ℝ) {k : ℕ} (hk : 1 ≤ k) : 1 < Real.log (Useq M k) := by
  rw [log_Useq]
  linarith [Hseq_pos M hk]

/-- `U_1 = r_1`. -/
theorem Useq_one {M : ℝ} (hM : 0 < M) : Useq M 1 = rseq M 1 := by
  have := Useq_succ hM 0
  rwa [Useq_zero, mul_one] at this

/-- Uniqueness of the paper's sequences. -/
theorem Useq_unique {M : ℝ} (hM : 0 < M) {n : ℕ} {r U : ℕ → ℝ} (h0 : U 0 = 1)
    (hr : ∀ k, 1 ≤ k → k ≤ n → 0 < r k)
    (hU : ∀ k, 1 ≤ k → k ≤ n → U k = r k * U (k - 1))
    (hrU : ∀ k, 1 ≤ k → k ≤ n → r k * (Real.log (U k) - 1) = M)
    (hlog : ∀ k, 1 ≤ k → k ≤ n → 1 < Real.log (U k)) :
    (∀ k, k ≤ n → U k = Useq M k) ∧ (∀ k, 1 ≤ k → k ≤ n → r k = rseq M k) := by
  have key : ∀ k, k + 1 ≤ n → U k = Useq M k →
      Real.log (U (k + 1)) - 1 = Hseq M (k + 1) ∧ U (k + 1) = Useq M (k + 1) := by
    intro k hk hUk
    have h1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hrp := hr _ h1 hk
    have hUe := hU _ h1 hk
    have hre := hrU _ h1 hk
    have hl := hlog _ h1 hk
    simp only [Nat.add_sub_cancel] at hUe
    have hh : 0 < Real.log (U (k + 1)) - 1 := by linarith
    have hUpos : 0 < U (k + 1) := by
      rw [hUe, hUk]
      exact mul_pos hrp (Useq_pos M k)
    have hlogU : Real.log (U (k + 1)) = Real.log (r (k + 1)) + (Hseq M k + 1) := by
      rw [hUe, hUk, Real.log_mul hrp.ne' (Useq_pos M k).ne', log_Useq]
    have hrM : r (k + 1) = M / (Real.log (U (k + 1)) - 1) := by
      rw [eq_div_iff hh.ne']
      exact hre
    have hlogr : Real.log (r (k + 1))
        = Real.log M - Real.log (Real.log (U (k + 1)) - 1) := by
      rw [hrM, Real.log_div hM.ne' hh.ne']
    have hH : Real.log (U (k + 1)) - 1 = Hseq M (k + 1) :=
      hsol_unique hh (by linarith)
    refine ⟨hH, ?_⟩
    calc U (k + 1) = Real.exp (Real.log (U (k + 1))) := (Real.exp_log hUpos).symm
      _ = Useq M (k + 1) := by
        unfold Useq
        rw [show Real.log (U (k + 1)) = Hseq M (k + 1) + 1 by linarith]
  have hall : ∀ k, k ≤ n → U k = Useq M k := by
    intro k
    induction k with
    | zero => intro _; rw [h0, Useq_zero]
    | succ k ih => intro hk; exact (key k hk (ih (Nat.le_of_succ_le hk))).2
  refine ⟨hall, ?_⟩
  intro k hk1 hkn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hj := key j hkn (hall j (Nat.le_of_succ_le hkn))
  have hre := hrU _ hk1 hkn
  have hp := Hseq_succ_pos M j
  unfold rseq
  rw [eq_div_iff hp.ne', ← hj.1]
  exact hre

/-- `U_n = ∏_{k=1}^n r_k`. -/
theorem Useq_eq_prod {M : ℝ} (hM : 0 < M) (n : ℕ) :
    Useq M n = ∏ k ∈ Finset.Icc 1 n, rseq M k := by
  induction n with
  | zero => simp [Useq_zero]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Useq_succ hM, ih, mul_comm]

/-- `1 / U_n = ∏_{k=1}^n (H_k / M)`. -/
theorem one_div_Useq {M : ℝ} (hM : 0 < M) (n : ℕ) :
    1 / Useq M n = ∏ k ∈ Finset.Icc 1 n, (Hseq M k / M) := by
  rw [Useq_eq_prod hM, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  unfold rseq
  rw [inv_div]

/-- `1 / U_n = (∏_{k=1}^n H_k) / M^n`. -/
theorem one_div_Useq' {M : ℝ} (hM : 0 < M) (n : ℕ) :
    1 / Useq M n = (∏ k ∈ Finset.Icc 1 n, Hseq M k) / M ^ n := by
  rw [one_div_Useq hM, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
  simp

/-! ## R2: monotonicity and the bound `H_k ≤ k ln(eM/k)` -/

theorem log_exp_one_mul_div {M x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    Real.log (Real.exp 1 * M / x) = 1 + Real.log M - Real.log x := by
  rw [Real.log_div (mul_pos (Real.exp_pos 1) hM).ne' hx.ne',
    Real.log_mul (Real.exp_pos 1).ne' hM.ne', Real.log_exp]

theorem nat_mul_log_succ_sub_le (k : ℕ) :
    (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk')
    rw [Real.log_div hk1.ne' hk'.ne'] at h
    have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by
      rw [add_div, div_self hk'.ne']; ring
    rw [h2] at h
    calc (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ k * (1 / k) :=
          mul_le_mul_of_nonneg_left h hk'.le
      _ = 1 := mul_one_div_cancel hk'.ne'

theorem Hseq_succ_le_aux {M : ℝ} (k : ℕ) (hk : (k : ℝ) + 1 ≤ M) :
    Hseq M (k + 1) ≤ ((k : ℝ) + 1) * (1 + Real.log M - Real.log ((k : ℝ) + 1)) := by
  induction k with
  | zero =>
    rw [Hseq_succ, Hseq_zero]
    simp only [Nat.cast_zero, zero_add] at hk ⊢
    rw [Real.log_one, sub_zero, one_mul]
    have hl : 0 ≤ Real.log M := Real.log_nonneg hk
    have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + Real.log M)
    exact hsol_le (by linarith) (by linarith)
  | succ k ih =>
    push_cast at hk ⊢
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ih' := ih (by linarith)
    rw [Hseq_succ]
    have hlog : Real.log ((k : ℝ) + 1 + 1) ≤ Real.log M := Real.log_le_log (by linarith) hk
    have hGge : (k : ℝ) + 1 + 1
        ≤ ((k : ℝ) + 1 + 1) * (1 + Real.log M - Real.log ((k : ℝ) + 1 + 1)) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    have h2 := Real.log_le_log (by linarith : (0 : ℝ) < (k : ℝ) + 1 + 1) hGge
    have h1 := nat_mul_log_succ_sub_le (k + 1)
    push_cast at h1
    exact hsol_le (by linarith) (by linarith)

/-- The paper's bound `H_k ≤ k ln(eM/k)`, valid for every `1 ≤ k ≤ M`. -/
theorem Hseq_le_mul_log {M : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkM : (k : ℝ) ≤ M) :
    Hseq M k ≤ k * Real.log (Real.exp 1 * M / k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast at hkM ⊢
  rw [log_exp_one_mul_div (by linarith) (by linarith)]
  exact Hseq_succ_le_aux j hkM

theorem mul_log_step {M : ℝ} (k : ℕ) (hk : (k : ℝ) + 1 ≤ M) :
    (k : ℝ) * (1 + Real.log M - Real.log k)
      ≤ ((k : ℝ) + 1) * (1 + Real.log M - Real.log ((k : ℝ) + 1)) := by
  have h1 := nat_mul_log_succ_sub_le k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : Real.log ((k : ℝ) + 1) ≤ Real.log M := Real.log_le_log (by linarith) hk
  linarith

/-- `x ↦ x (1 + ln M - ln x)` is nondecreasing on the integers `≤ M`. -/
theorem mul_log_mono {M : ℝ} {k n : ℕ} (hkn : k ≤ n) (hn : (n : ℝ) ≤ M) :
    (k : ℝ) * (1 + Real.log M - Real.log k) ≤ (n : ℝ) * (1 + Real.log M - Real.log n) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    push_cast at hn ⊢
    exact (ih (by linarith)).trans (mul_log_step n hn)

/-- `k ln(eM/k) ≤ n ln(eM/n)` for `1 ≤ k ≤ n ≤ M`. -/
theorem mul_log_exp_mono {M : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : (n : ℝ) ≤ M) :
    (k : ℝ) * Real.log (Real.exp 1 * M / k) ≤ (n : ℝ) * Real.log (Real.exp 1 * M / n) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  rw [log_exp_one_mul_div (by linarith) (by linarith),
    log_exp_one_mul_div (by linarith) (by linarith)]
  exact mul_log_mono hkn hn

/-- `k ≤ k ln(eM/k)` for `1 ≤ k ≤ M`. -/
theorem le_mul_log_exp {M : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkM : (k : ℝ) ≤ M) :
    (k : ℝ) ≤ k * Real.log (Real.exp 1 * M / k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [log_exp_one_mul_div (by linarith) (by linarith)]
  have hlog : Real.log k ≤ Real.log M := Real.log_le_log (by linarith) hkM
  exact le_mul_of_one_le_right (by linarith) (by linarith)

section Range

variable {M : ℝ} {n : ℕ}

/-- `H_k < M` in the range `1 ≤ k ≤ n ≤ M`, `n ln(eM/n) < M`. -/
theorem Hseq_lt (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : Hseq M k < M := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h1 := Hseq_le_mul_log hk1 (hkn'.trans hnM)
  have h2 := mul_log_exp_mono hk1 hkn hnM
  linarith

/-- `H_{k-1} < H_k`. -/
theorem Hseq_pred_lt (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : Hseq M (k - 1) < Hseq M k := by
  have hlt := Hseq_lt hnM hn hk1 hkn
  have hlog := Real.log_lt_log (Hseq_pos M hk1) hlt
  have hs := Hseq_spec M hk1
  linarith

/-- `H_i ≤ H_k` for `i ≤ k ≤ n`. -/
theorem Hseq_le_of_le (hnM : (n : ℝ) ≤ M)
    (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {i k : ℕ} (hik : i ≤ k) (hkn : k ≤ n) : Hseq M i ≤ Hseq M k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have := Hseq_pred_lt hnM hn (Nat.le_add_left 1 k) hkn
    simp only [Nat.add_sub_cancel] at this
    exact (ih (Nat.le_of_succ_le hkn)).trans this.le

/-- `r_k > 1`. -/
theorem one_lt_rseq (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 1 < rseq M k := by
  unfold rseq
  rw [one_lt_div (Hseq_pos M hk1)]
  exact Hseq_lt hnM hn hk1 hkn

/-- The ratios decrease: `r_k ≤ r_i` for `1 ≤ i ≤ k ≤ n`. -/
theorem rseq_le_of_le (hnM : (n : ℝ) ≤ M)
    (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k ≤ n) : rseq M k ≤ rseq M i := by
  have hk1 : 1 ≤ k := hi.trans hik
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hM : 0 ≤ M := by linarith
  exact div_le_div_of_nonneg_left hM (Hseq_pos M hi) (Hseq_le_of_le hnM hn hik hkn)

/-- The ratios decrease: `r_k ≤ r_{k-1}` for `2 ≤ k ≤ n`. -/
theorem rseq_le_pred (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) : rseq M k ≤ rseq M (k - 1) :=
  rseq_le_of_le hnM hn (by omega) (Nat.sub_le k 1) hkn

/-- The ratios strictly decrease: `r_k < r_{k-1}` for `2 ≤ k ≤ n`. -/
theorem rseq_lt_pred (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) : rseq M k < rseq M (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hM : 0 < M := by linarith
  exact div_lt_div_of_pos_left hM (Hseq_pos M (by omega)) (Hseq_pred_lt hnM hn hk1 hkn)

/-- `r_k ≥ M / (k ln(eM/k))` for `1 ≤ k ≤ M`. -/
theorem rseq_ge {k : ℕ} (hk1 : 1 ≤ k) (hkM : (k : ℝ) ≤ M) :
    M / (k * Real.log (Real.exp 1 * M / k)) ≤ rseq M k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hM : 0 ≤ M := by linarith
  exact div_le_div_of_nonneg_left hM (Hseq_pos M hk1) (Hseq_le_mul_log hk1 hkM)

/-- `U_{k-1} < U_k`. -/
theorem Useq_pred_lt (hnM : (n : ℝ) ≤ M) (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : Useq M (k - 1) < Useq M k := by
  unfold Useq
  exact Real.exp_lt_exp.mpr (by linarith [Hseq_pred_lt hnM hn hk1 hkn])

/-- `U_i ≤ U_k` for `i ≤ k ≤ n`. -/
theorem Useq_le_of_le (hnM : (n : ℝ) ≤ M)
    (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {i k : ℕ} (hik : i ≤ k) (hkn : k ≤ n) : Useq M i ≤ Useq M k := by
  unfold Useq
  exact Real.exp_le_exp.mpr (by linarith [Hseq_le_of_le hnM hn hik hkn])

/-- `r_k ^ k ≤ U_k` for `k ≤ n` (the ratios decrease). -/
theorem rseq_pow_le_Useq (hnM : (n : ℝ) ≤ M)
    (hn : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : rseq M k ^ k ≤ Useq M k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hM : 0 < M := by linarith
  rw [Useq_eq_prod hM]
  have hc : rseq M k ^ k = ∏ _i ∈ Finset.Icc 1 k, rseq M k := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hc]
  refine Finset.prod_le_prod₀ (fun i _ => (rseq_pos hM hk1).le) (fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  exact rseq_le_of_le hnM hn hi.1 hi.2 hkn

/-- `1 < U_k` for `1 ≤ k` (no range condition needed). -/
theorem one_lt_Useq (M : ℝ) {k : ℕ} (hk1 : 1 ≤ k) : 1 < Useq M k := by
  unfold Useq
  have h1 := Real.add_one_le_exp (Hseq M k + 1)
  have h2 := Hseq_pos M hk1
  linarith

end Range

/-- A clean sufficient condition (`η₁ = 1/8`): if `8 n ≤ M` then `n ln(eM/n) ≤ M/2`. -/
theorem mul_log_le_half {n : ℕ} {M : ℝ} (hn : 1 ≤ n) (hM : 8 * (n : ℝ) ≤ M) :
    (n : ℝ) * Real.log (Real.exp 1 * M / n) ≤ M / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 < M := by linarith
  have h8n : (0 : ℝ) < 8 * n := by linarith
  rw [log_exp_one_mul_div hM0 hn0]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos (div_pos hM0 h8n)
  rw [Real.log_div hM0.ne' h8n.ne', Real.log_mul (by norm_num) hn0.ne', h8] at h3
  have h4 : (n : ℝ) * (M / (8 * n)) = M / 8 := by field_simp
  have h5 : (n : ℝ) * (1 + Real.log M - Real.log n) ≤ n * (M / (8 * n) + 2.08) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0.le
  rw [mul_add, h4] at h5
  linarith

/-- The range conditions of R2 hold when `1 ≤ n` and `8 n ≤ M`. -/
theorem range_of_eight_mul_le {n : ℕ} {M : ℝ} (hn : 1 ≤ n) (hM : 8 * (n : ℝ) ≤ M) :
    (n : ℝ) ≤ M ∧ (n : ℝ) * Real.log (Real.exp 1 * M / n) < M := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := mul_log_le_half hn hM
  exact ⟨by linarith, by linarith⟩

/-- R2 in one statement under the explicit condition `8 n ≤ M`. -/
theorem ratios_of_eight_mul_le {n : ℕ} {M : ℝ} (hM : 8 * (n : ℝ) ≤ M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Hseq M k ≤ k * Real.log (Real.exp 1 * M / k) ∧ Hseq M k < M ∧
      Hseq M (k - 1) < Hseq M k ∧ 1 < rseq M k ∧ (2 ≤ k → rseq M k ≤ rseq M (k - 1)) ∧
      M / (k * Real.log (Real.exp 1 * M / k)) ≤ rseq M k := by
  obtain ⟨h1, h2⟩ := range_of_eight_mul_le (hk1.trans hkn) hM
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  exact ⟨Hseq_le_mul_log hk1 (hkn'.trans h1), Hseq_lt h1 h2 hk1 hkn,
    Hseq_pred_lt h1 h2 hk1 hkn, one_lt_rseq h1 h2 hk1 hkn,
    fun hk2 => rseq_le_pred h1 h2 hk2 hkn, rseq_ge hk1 (hkn'.trans h1)⟩

/-! ## R3: the first ratio -/

theorem one_le_log_of_exp_one_le {M : ℝ} (hM : Real.exp 1 ≤ M) : 1 ≤ Real.log M :=
  (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hM)).mpr hM

theorem Hseq_one (M : ℝ) : Hseq M 1 = hsol (Real.log M - 1) := by
  change hsol (Hseq M 0 + Real.log M) = _
  rw [Hseq_zero]
  congr 1
  ring

/-- `H_1 + ln H_1 = ln M - 1`. -/
theorem Hseq_one_spec (M : ℝ) : Hseq M 1 + Real.log (Hseq M 1) = Real.log M - 1 := by
  rw [Hseq_one]
  exact hsol_spec _

/-- `H_1 ≤ ln M` for `M ≥ e`. -/
theorem Hseq_one_le_log {M : ℝ} (hM : Real.exp 1 ≤ M) : Hseq M 1 ≤ Real.log M := by
  have hJ := one_le_log_of_exp_one_le hM
  have hLJ := Real.log_nonneg hJ
  rw [Hseq_one]
  exact hsol_le (by linarith) (by linarith)

/-- `ln M / 2 ≤ H_1` for `M > 1`. -/
theorem half_log_le_Hseq_one {M : ℝ} (hM : 1 < M) : Real.log M / 2 ≤ Hseq M 1 := by
  have hJ : 0 < Real.log M := Real.log_pos hM
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log M / 2)
  rw [Hseq_one]
  exact le_hsol (by linarith)

/-- `ln M - ln ln M - 1 ≤ H_1` for `M ≥ e`. -/
theorem log_sub_loglog_le_Hseq_one {M : ℝ} (hM : Real.exp 1 ≤ M) :
    Real.log M - Real.log (Real.log M) - 1 ≤ Hseq M 1 := by
  have hJ := one_le_log_of_exp_one_le hM
  have hLJ := Real.log_nonneg hJ
  by_cases hpos : 0 < Real.log M - Real.log (Real.log M) - 1
  · have h3 := Real.log_le_log hpos (by linarith : Real.log M - Real.log (Real.log M) - 1
      ≤ Real.log M)
    rw [Hseq_one]
    exact le_hsol (by linarith)
  · exact (not_lt.mp hpos).trans (Hseq_pos M le_rfl).le

/-- `M / ln M ≤ r_1` for `M ≥ e`. -/
theorem div_log_le_rseq_one {M : ℝ} (hM : Real.exp 1 ≤ M) : M / Real.log M ≤ rseq M 1 := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM
  exact div_le_div_of_nonneg_left hM0.le (Hseq_pos M le_rfl) (Hseq_one_le_log hM)

/-- `r_1 ≤ 2 M / ln M` for `M > 1`. -/
theorem rseq_one_le {M : ℝ} (hM : 1 < M) : rseq M 1 ≤ 2 * M / Real.log M := by
  have hJ : 0 < Real.log M := Real.log_pos hM
  have h := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ M)
    (by linarith : 0 < Real.log M / 2) (half_log_le_Hseq_one hM)
  have e : M / (Real.log M / 2) = 2 * M / Real.log M := by field_simp
  rw [e] at h
  exact h

/-- R3: `r_1` is within constant factors of `M / ln M` (all `M ≥ e`). -/
theorem rseq_one_bounds {M : ℝ} (hM : Real.exp 1 ≤ M) :
    M / Real.log M ≤ rseq M 1 ∧ rseq M 1 ≤ 2 * M / Real.log M := by
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact ⟨div_log_le_rseq_one hM, rseq_one_le (lt_of_lt_of_le h1 hM)⟩

/-! ## R4: fixed-depth expansion -/

/-- `∑_{k=1}^n (ln(k!) + 1) / k`, the constant of the paper's fixed-depth expansion. -/
noncomputable def ratioConst (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (Real.log (k.factorial : ℝ) + 1) / k

theorem ratioConst_succ (n : ℕ) :
    ratioConst (n + 1)
      = ratioConst n + (Real.log ((n + 1).factorial : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold ratioConst
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

theorem ratioConst_term_nonneg (k : ℕ) : 0 ≤ (Real.log (k.factorial : ℝ) + 1) / k :=
  div_nonneg (by have := Real.log_natCast_nonneg k.factorial; linarith) (Nat.cast_nonneg k)

theorem ratioConst_nonneg (n : ℕ) : 0 ≤ ratioConst n :=
  Finset.sum_nonneg (fun k _ => ratioConst_term_nonneg k)

theorem ratioConst_mono {k n : ℕ} (h : k ≤ n) : ratioConst k ≤ ratioConst n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    (fun i _ _ => ratioConst_term_nonneg i)

theorem log_factorial_succ (k : ℕ) :
    Real.log ((k + 1).factorial : ℝ) = Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]

/-- Lower bound of the expansion, with no error term:
`k J - k ln J - ln k! - 1 ≤ H_k` whenever `J = ln M ≥ 1`. -/
theorem Hseq_ge_expansion {M : ℝ} (hJ : 1 ≤ Real.log M) (k : ℕ) :
    k * Real.log M - k * Real.log (Real.log M) - Real.log (k.factorial : ℝ) - 1
      ≤ Hseq M k := by
  have hLJ : 0 ≤ Real.log (Real.log M) := Real.log_nonneg hJ
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hF : 0 ≤ Real.log (k.factorial : ℝ) := Real.log_natCast_nonneg _
    have hl1 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [log_factorial_succ, Hseq_succ]
    push_cast
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((k : ℝ) + 1) * Real.log M
        - ((k : ℝ) + 1) * Real.log (Real.log M)
        - (Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ)) - 1 := ⟨_, rfl⟩
    rw [← ha]
    by_cases hpos : 0 < a
    · have hprod := mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) hLJ
      have hle : a ≤ ((k : ℝ) + 1) * Real.log M := by rw [ha]; linarith
      have h3 := Real.log_le_log hpos hle
      rw [Real.log_mul (by linarith : (0 : ℝ) < (k : ℝ) + 1).ne'
        (by linarith : (0 : ℝ) < Real.log M).ne'] at h3
      exact le_hsol (by rw [ha] at h3 ⊢; linarith)
    · exact (not_lt.mp hpos).trans (hsol_pos _).le

/-- Upper bound of the expansion with an explicit error term. -/
theorem Hseq_le_expansion {M : ℝ} (hJ : 1 ≤ Real.log M) (k : ℕ)
    (hk : 2 * (Real.log (Real.log M) + Real.log (k.factorial : ℝ) + 1) ≤ Real.log M) :
    Hseq M k ≤ k * Real.log M - k * Real.log (Real.log M) - Real.log (k.factorial : ℝ) - 1
      + 2 * (k * Real.log (Real.log M) + ratioConst k) / Real.log M := by
  have hLJ : 0 ≤ Real.log (Real.log M) := Real.log_nonneg hJ
  induction k with
  | zero => simp [ratioConst]
  | succ k ih =>
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hF : 0 ≤ Real.log (k.factorial : ℝ) := Real.log_natCast_nonneg _
    have hl1 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have lower := Hseq_ge_expansion hJ (k + 1)
    have spec := Hseq_succ_spec M k
    rw [log_factorial_succ] at hk lower
    rw [ratioConst_succ, log_factorial_succ]
    push_cast at lower ⊢
    have ih' := ih (by linarith)
    have hm1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hmJ : 0 < ((k : ℝ) + 1) * Real.log M := mul_pos (by linarith) (by linarith)
    have hx := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
    have hy : Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) + 1
        ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) + 1) :=
      le_mul_of_one_le_left (by linarith) hm1
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((k : ℝ) + 1) * Real.log (Real.log M)
        + Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) + 1 := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((k : ℝ) + 1) * Real.log M - w := ⟨_, rfl⟩
    have hprod := mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) hLJ
    have hw0 : 0 ≤ w := by rw [hw]; linarith
    have hw2 : 2 * w ≤ ((k : ℝ) + 1) * Real.log M := by rw [hw]; linarith
    have hapos : 0 < a := by linarith
    have haH : a ≤ Hseq M (k + 1) := by rw [ha, hw]; linarith
    have hlogH := Real.log_le_log hapos haH
    have h3 := Real.log_le_sub_one_of_pos (div_pos hmJ hapos)
    rw [Real.log_div hmJ.ne' hapos.ne',
      Real.log_mul (by linarith : (0 : ℝ) < (k : ℝ) + 1).ne'
        (by linarith : (0 : ℝ) < Real.log M).ne'] at h3
    have h4 : ((k : ℝ) + 1) * Real.log M / a - 1
        ≤ 2 * w / (((k : ℝ) + 1) * Real.log M) := by
      rw [div_sub_one hapos.ne', show ((k : ℝ) + 1) * Real.log M - a = w by rw [ha]; ring,
        div_le_div_iff₀ hapos hmJ]
      nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 2 * a - ((k : ℝ) + 1) * Real.log M)]
    have h5 : 2 * (k * Real.log (Real.log M) + ratioConst k) / Real.log M
          + 2 * w / (((k : ℝ) + 1) * Real.log M)
        = 2 * (((k : ℝ) + 1) * Real.log (Real.log M) + (ratioConst k
            + (Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) + 1) / ((k : ℝ) + 1)))
            / Real.log M := by
      rw [hw]
      field_simp
      ring
    linarith

theorem log_le_two_sqrt {J : ℝ} (hJ : 0 < J) : Real.log J ≤ 2 * √J := by
  have hs : 0 < √J := Real.sqrt_pos.mpr hJ
  have := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hJ.le] at this
  linarith

/-- R4(a), explicit form: for `J = ln M ≥ e` and `J ≥ 16 (2 + ln n!)²`, every `k ≤ n` has
`|H_k - (k J - k ln J - ln k! - 1)| ≤ 2 (n + ratioConst n) ln J / J`. -/
theorem Hseq_expansion_explicit {M : ℝ} {n : ℕ} (hJ1 : Real.exp 1 ≤ Real.log M)
    (hJ2 : 16 * (2 + Real.log (n.factorial : ℝ)) ^ 2 ≤ Real.log M) {k : ℕ} (hkn : k ≤ n) :
    |Hseq M k - (k * Real.log M - k * Real.log (Real.log M) - Real.log (k.factorial : ℝ) - 1)|
      ≤ 2 * (n + ratioConst n) * Real.log (Real.log M) / Real.log M := by
  have hJ : 1 ≤ Real.log M := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hJpos : 0 < Real.log M := by linarith
  have hLJ : 1 ≤ Real.log (Real.log M) := one_le_log_of_exp_one_le hJ1
  have hFn : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_natCast_nonneg _
  have hFk : Real.log (k.factorial : ℝ) ≤ Real.log (n.factorial : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le hkn)
  have hs0 : 0 ≤ √(Real.log M) := Real.sqrt_nonneg _
  have hss : √(Real.log M) * √(Real.log M) = Real.log M := Real.mul_self_sqrt hJpos.le
  have h4K : 4 * (2 + Real.log (n.factorial : ℝ)) ≤ √(Real.log M) := by
    have h := Real.abs_le_sqrt (x := 4 * (2 + Real.log (n.factorial : ℝ)))
      (y := Real.log M) (by nlinarith)
    exact (le_abs_self _).trans h
  have hLs := log_le_two_sqrt hJpos
  have hcond : 2 * (Real.log (Real.log M) + Real.log (k.factorial : ℝ) + 1) ≤ Real.log M := by
    have e1 : Real.log (n.factorial : ℝ) ≤ Real.log (Real.log M) * Real.log (n.factorial : ℝ) :=
      le_mul_of_one_le_left hFn hLJ
    have e2 : Real.log (Real.log M) * (2 + Real.log (n.factorial : ℝ))
        ≤ 2 * √(Real.log M) * (2 + Real.log (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hLs (by linarith)
    have e3 : 4 * (2 + Real.log (n.factorial : ℝ)) * √(Real.log M)
        ≤ √(Real.log M) * √(Real.log M) := mul_le_mul_of_nonneg_right h4K hs0
    nlinarith
  have hup := Hseq_le_expansion hJ k hcond
  have hlo := Hseq_ge_expansion hJ k
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hrc := ratioConst_mono hkn
  have hrc0 := ratioConst_nonneg n
  have hnum : 2 * (k * Real.log (Real.log M) + ratioConst k)
      ≤ 2 * (n + ratioConst n) * Real.log (Real.log M) := by
    have e1 : (k : ℝ) * Real.log (Real.log M) ≤ n * Real.log (Real.log M) :=
      mul_le_mul_of_nonneg_right hkn' (by linarith)
    have e2 : ratioConst n ≤ ratioConst n * Real.log (Real.log M) :=
      le_mul_of_one_le_right hrc0 hLJ
    nlinarith
  have hdiv : 2 * (k * Real.log (Real.log M) + ratioConst k) / Real.log M
      ≤ 2 * (n + ratioConst n) * Real.log (Real.log M) / Real.log M :=
    (div_le_div_iff_of_pos_right hJpos).mpr hnum
  have hC0 : 0 ≤ 2 * (n + ratioConst n) * Real.log (Real.log M) / Real.log M := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hJpos.le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- R4(a): the fixed-depth expansion `H_k = k J - k ln J - ln k! - 1 + O_n(ln J / J)`. -/
theorem Hseq_expansion (n : ℕ) : ∃ C M₀ : ℝ, ∀ M ≥ M₀, ∀ k, 1 ≤ k → k ≤ n →
    |Hseq M k - (k * Real.log M - k * Real.log (Real.log M) - Real.log (k.factorial : ℝ) - 1)|
      ≤ C * Real.log (Real.log M) / Real.log M := by
  refine ⟨2 * (n + ratioConst n),
    Real.exp (max (Real.exp 1) (16 * (2 + Real.log (n.factorial : ℝ)) ^ 2)), ?_⟩
  intro M hM k _ hkn
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM
  have hmax := (Real.le_log_iff_exp_le hM0).mpr hM
  exact Hseq_expansion_explicit ((le_max_left _ _).trans hmax) ((le_max_right _ _).trans hmax) hkn

/-- The Weierstrass product inequality. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)])
    have ha0 := h0 a (Finset.mem_insert_self a s)
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hP1)]

theorem prod_Icc_cast_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (k : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ih, Nat.factorial_succ]
    push_cast
    ring

/-- R4(b), product form (the paper's displayed expansion, with no second-order term needed):
`∏_{k=1}^n H_k ≥ n! J^n (1 - (n ln J + ∑_{k=1}^n (ln(k!)+1)/k) / J)` whenever `J = ln M ≥ 1`. -/
theorem prod_Hseq_ge {M : ℝ} (hJ : 1 ≤ Real.log M) (n : ℕ) :
    (n.factorial : ℝ) * Real.log M ^ n
        * (1 - (n * Real.log (Real.log M) + ratioConst n) / Real.log M)
      ≤ ∏ k ∈ Finset.Icc 1 n, Hseq M k := by
  have hJpos : 0 < Real.log M := by linarith
  have hLJ : 0 ≤ Real.log (Real.log M) := Real.log_nonneg hJ
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun k : ℕ =>
      ((k : ℝ) * Real.log (Real.log M) + Real.log (k.factorial : ℝ) + 1)
        / ((k : ℝ) * Real.log M) := ⟨_, rfl⟩
  have hk1 : ∀ k ∈ Finset.Icc 1 n, (1 : ℝ) ≤ k := fun k hk => by
    exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hu0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ u k := fun k hk => by
    have hk' := hk1 k hk
    have hF : 0 ≤ Real.log (k.factorial : ℝ) := Real.log_natCast_nonneg _
    rw [hu]
    exact div_nonneg (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) hLJ])
      (mul_nonneg (by linarith) hJpos.le)
  have hsum : ∑ k ∈ Finset.Icc 1 n, u k
      = (n * Real.log (Real.log M) + ratioConst n) / Real.log M := by
    have hterm : ∀ k ∈ Finset.Icc 1 n, u k = Real.log (Real.log M) / Real.log M
        + (Real.log (k.factorial : ℝ) + 1) / k / Real.log M := fun k hk => by
      have hk' := hk1 k hk
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      rw [hu]
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      ← Finset.sum_div]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, ratioConst]
    ring
  have hprodK : ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) * Real.log M)
      = (n.factorial : ℝ) * Real.log M ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      prod_Icc_cast_eq_factorial]
  have hHpos : ∀ k ∈ Finset.Icc 1 n, 0 ≤ Hseq M k := fun k hk =>
    (Hseq_pos M (Finset.mem_Icc.mp hk).1).le
  rw [← hsum]
  by_cases hS : ∑ k ∈ Finset.Icc 1 n, u k < 1
  · have hu1 : ∀ k ∈ Finset.Icc 1 n, u k ≤ 1 := fun k hk =>
      (Finset.single_le_sum hu0 hk).trans hS.le
    have hW := one_sub_sum_le_prod_one_sub (Finset.Icc 1 n) u hu0 hu1
    have hK0 : 0 ≤ ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) * Real.log M) :=
      Finset.prod_nonneg (fun k hk => mul_nonneg (by linarith [hk1 k hk]) hJpos.le)
    calc (n.factorial : ℝ) * Real.log M ^ n * (1 - ∑ k ∈ Finset.Icc 1 n, u k)
        ≤ (∏ k ∈ Finset.Icc 1 n, ((k : ℝ) * Real.log M))
            * ∏ k ∈ Finset.Icc 1 n, (1 - u k) := by
          rw [hprodK]
          exact mul_le_mul_of_nonneg_left hW (by rw [← hprodK]; exact hK0)
      _ = ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) * Real.log M * (1 - u k)) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ k ∈ Finset.Icc 1 n, Hseq M k := by
          refine Finset.prod_le_prod₀ (fun k hk => mul_nonneg
            (mul_nonneg (by linarith [hk1 k hk]) hJpos.le) (sub_nonneg.mpr (hu1 k hk)))
            (fun k hk => ?_)
          have hk' := hk1 k hk
          have hlo := Hseq_ge_expansion hJ k
          have e : (k : ℝ) * Real.log M * (1 - u k)
              = k * Real.log M - k * Real.log (Real.log M) - Real.log (k.factorial : ℝ) - 1 := by
            have hk0 : (k : ℝ) ≠ 0 := by linarith
            rw [hu]
            field_simp
            ring
          rw [e]
          exact hlo
  · have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) * Real.log M ^ n :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hJpos.le n)
    exact (mul_nonpos_of_nonneg_of_nonpos hfac (by linarith)).trans
      (Finset.prod_nonneg hHpos)

/-- R4(b), in the shape of the paper's display with an existential second-order constant
(which can in fact be taken to be `0`). -/
theorem prod_Hseq_ge_paper (n : ℕ) : ∃ C' M₀ : ℝ, ∀ M ≥ M₀,
    (n.factorial : ℝ) * Real.log M ^ n
        * (1 - (n * Real.log (Real.log M)
              + ∑ k ∈ Finset.Icc 1 n, (Real.log (k.factorial : ℝ) + 1) / k) / Real.log M
            - C' * Real.log (Real.log M) ^ 2 / Real.log M ^ 2)
      ≤ ∏ k ∈ Finset.Icc 1 n, Hseq M k := by
  refine ⟨0, Real.exp 1, fun M hM => ?_⟩
  have h := prod_Hseq_ge (one_le_log_of_exp_one_le hM) n
  simpa [ratioConst] using h

/-- R4(b), explicit: `n! (J/M)^n (1 - (n ln J + ratioConst n)/J) ≤ 1/U_n` for `M ≥ e`. -/
theorem one_div_Useq_ge {M : ℝ} (hM : Real.exp 1 ≤ M) (n : ℕ) :
    (n.factorial : ℝ) * (Real.log M / M) ^ n
        * (1 - (n * Real.log (Real.log M) + ratioConst n) / Real.log M)
      ≤ 1 / Useq M n := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM
  have h := prod_Hseq_ge (one_le_log_of_exp_one_le hM) n
  have hMn : 0 < M ^ n := pow_pos hM0 n
  rw [one_div_Useq' hM0, div_pow, le_div_iff₀ hMn]
  calc (n.factorial : ℝ) * (Real.log M ^ n / M ^ n)
        * (1 - (n * Real.log (Real.log M) + ratioConst n) / Real.log M) * M ^ n
      = (n.factorial : ℝ) * Real.log M ^ n
        * (1 - (n * Real.log (Real.log M) + ratioConst n) / Real.log M) := by
        field_simp
    _ ≤ _ := h

/-- The error term of the expansion is at most `ε` once `J ≥ 1` and
`J ≥ ((2 n + ratioConst n) / ε)²`. -/
theorem expansion_err_le {n : ℕ} {J ε : ℝ} (hε : 0 < ε) (hJ1 : 1 ≤ J)
    (hJ : ((2 * n + ratioConst n) / ε) ^ 2 ≤ J) :
    (n * Real.log J + ratioConst n) / J ≤ ε := by
  have hJpos : 0 < J := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrc0 := ratioConst_nonneg n
  have hs1 : 1 ≤ √J := Real.one_le_sqrt.mpr hJ1
  have hss : √J * √J = J := Real.mul_self_sqrt hJpos.le
  have hLs := log_le_two_sqrt hJpos
  have hq : (2 * n + ratioConst n) / ε ≤ √J := (le_abs_self _).trans (Real.abs_le_sqrt hJ)
  rw [div_le_iff₀ hε] at hq
  rw [div_le_iff₀ hJpos]
  have e1 : (n : ℝ) * Real.log J ≤ n * (2 * √J) := mul_le_mul_of_nonneg_left hLs hn0
  have e2 : ratioConst n ≤ ratioConst n * √J := le_mul_of_one_le_right hrc0 hs1
  have e3 : (2 * n + ratioConst n) * √J ≤ √J * ε * √J :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith

/-- R4(b) corollary, explicit threshold: `(1 - ε) n! (J/M)^n ≤ 1/U_n` once `ln M ≥ 1` and
`ln M ≥ ((2 n + ratioConst n) / ε)²`. -/
theorem one_div_Useq_ge_of_le {M ε : ℝ} (hε : 0 < ε) (hM : Real.exp 1 ≤ M) (n : ℕ)
    (hJ : ((2 * n + ratioConst n) / ε) ^ 2 ≤ Real.log M) :
    (1 - ε) * (n.factorial : ℝ) * (Real.log M / M) ^ n ≤ 1 / Useq M n := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM
  have hJ1 := one_le_log_of_exp_one_le hM
  have herr := expansion_err_le hε hJ1 hJ
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) * (Real.log M / M) ^ n :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by linarith) hM0.le) n)
  have h := one_div_Useq_ge hM n
  have h2 : (1 - ε) * ((n.factorial : ℝ) * (Real.log M / M) ^ n)
      ≤ (n.factorial : ℝ) * (Real.log M / M) ^ n
        * (1 - (n * Real.log (Real.log M) + ratioConst n) / Real.log M) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hfac
  linarith

/-- R4(b) corollary: `(1 - ε) n! (J/M)^n ≤ 1/U_n` for all large `M`. -/
theorem one_div_Useq_ge_eps (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ M₀ : ℝ, ∀ M ≥ M₀,
    (1 - ε) * (n.factorial : ℝ) * (Real.log M / M) ^ n ≤ 1 / Useq M n := by
  refine ⟨Real.exp (max 1 (((2 * n + ratioConst n) / ε) ^ 2)), fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM
  have hmax := (Real.le_log_iff_exp_le hM0).mpr hM
  have hM1 : Real.exp 1 ≤ M :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans hM
  exact one_div_Useq_ge_of_le hε hM1 n ((le_max_right _ _).trans hmax)

end AdaptiveSearch
