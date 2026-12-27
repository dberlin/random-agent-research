module

public import RefinedDefs

@[expose] public section

/-! # The explicit-constant verification of Theorem 4's parameters

Pure real analysis: for `A = ln (α R)` large and `n ≤ η₀ ln R`, the paper's parameter choices
(`thetaP`, `epsP`, `zP`, `tP`, `mP`) satisfy every numerical hypothesis of `RefinedParams`
whenever `0 < T < X1`, and `X1` is at least `α β R / U_n · exp (-65536 Ξ)`. -/

namespace AdaptiveSearch

open Finset

/-! ## Elementary helpers -/

theorem psi_ge_mul {s f : ℝ} (hf : 0 < f) : s * (Real.log (s / f) - 1) ≤ psi s f := by
  unfold psi; linarith

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right h hpos.le]

theorem neg_two_mul_le_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.add_one_le_exp (2 * x)
  have hp := Real.exp_pos (-(2 * x))
  have he : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem exp_two_le : Real.exp 2 ≤ 16 := by
  have h := exp_le_one_add_two_mul (x := 1 / 2) (by norm_num) (by norm_num)
  have e : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := (Real.exp_pos (1 / 2)).le
  calc Real.exp (1 / 2) ^ 4 ≤ (1 + 2 * (1 / 2)) ^ 4 := pow_le_pow_left₀ h0 h 4
    _ = 16 := by norm_num

/-- Decreasing-by-half sums: `∑_{i ∈ [a, N)} f i ≤ 2 f a`. -/
theorem sum_Ico_le_two_mul_first {f : ℕ → ℝ} {a N : ℕ} (haN : a ≤ N)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, a ≤ i → i + 1 < N → 2 * f (i + 1) ≤ f i) :
    ∑ i ∈ Ico a N, f i ≤ 2 * f a := by
  rcases Nat.eq_or_lt_of_le haN with heq | hlt
  · subst heq; simp; linarith [h0 a]
  have key : ∀ b, a ≤ b → b < N → ∑ i ∈ Ico a (b + 1), f i + f b ≤ 2 * f a := by
    intro b hab hbN
    induction b, hab using Nat.le_induction with
    | base => rw [Nat.Ico_succ_singleton, sum_singleton]; linarith
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h1 := ih (by omega)
      have h2 := h b hab hbN
      linarith
  have h3 := key (N - 1) (by omega) (by omega)
  rw [show N - 1 + 1 = N by omega] at h3
  linarith [h0 (N - 1)]

/-- Increasing-by-double sums: `∑_{i ∈ [a, b]} f i ≤ 2 f b`. -/
theorem sum_Ico_le_two_mul_last {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, a ≤ i → i < b → 2 * f i ≤ f (i + 1)) :
    ∑ i ∈ Ico a (b + 1), f i ≤ 2 * f b := by
  induction b, hab using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, sum_singleton]; linarith [h0 a]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h1 := ih (fun i h1 h2 => h i h1 (by omega))
    have h2 := h b hab (by omega)
    linarith

theorem one_div_sqrt_le {x c : ℝ} (hc : 0 ≤ c) (h : 1 ≤ c ^ 2 * x) : 1 / √x ≤ c := by
  have hx : 0 < x := by
    by_contra hx
    have hx := not_lt.mp hx
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hx]
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [div_le_iff₀ hs]
  have e : √(c ^ 2 * x) = c * √x := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [← e]
  exact Real.one_le_sqrt.mpr h

theorem le_one_div_sqrt {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (h : c ^ 2 * x ≤ 1) :
    c ≤ 1 / √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [le_div_iff₀ hs]
  have e : √(c ^ 2 * x) = c * √x := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [← e]
  exact Real.sqrt_le_one.mpr h

theorem two_mul_one_div_sqrt_le {x y : ℝ} (hy : 0 < y) (h : 4 * y ≤ x) :
    2 * (1 / √x) ≤ 1 / √y := by
  have hx : 0 < x := by linarith
  rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy), one_mul]
  rw [Real.le_sqrt (by positivity) hx.le, mul_pow, Real.sq_sqrt hy.le]
  linarith

theorem one_div_sqrt_nonneg (x : ℝ) : 0 ≤ 1 / √x := one_div_nonneg.mpr (Real.sqrt_nonneg _)

/-! ## `θ` -/

theorem thetaP_pos {M : ℝ} (hM : 0 < M) : 0 < thetaP M :=
  Real.rpow_pos_of_pos (rseq_pos hM le_rfl) _

theorem thetaP_cube {M : ℝ} (hM : 0 < M) : thetaP M ^ 3 * rseq M 1 = 1 := by
  have hr := rseq_pos hM (le_refl 1)
  unfold thetaP
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    inv_mul_cancel₀ hr.ne']

theorem log_thetaP {M : ℝ} (hM : 0 < M) :
    Real.log (thetaP M) = -(Real.log (rseq M 1) / 3) := by
  have h := congrArg Real.log (thetaP_cube hM)
  rw [Real.log_mul (pow_ne_zero 3 (thetaP_pos hM).ne') (rseq_pos hM le_rfl).ne',
    Real.log_pow, Real.log_one] at h
  push_cast at h
  linarith

/-! ## The smallness conditions -/

/-- The smallness facts (S1–S7 of the spec) for `(M, A, n)`. -/
structure Small (M A : ℝ) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  AM : A ≤ M
  A_big : 2 ^ 10 ≤ A
  M_pos : 0 < M
  xio : Real.log (Real.exp 1 * A) / A ≤ 1 / 2 ^ 20
  θ_small : thetaP M ≤ 1 / 2 ^ 20
  nM : (n : ℝ) ≤ M
  nlog : (n : ℝ) * Real.log (Real.exp 1 * M / n) < M
  rn : 2 ^ 20 ≤ rseq M n
  ell : ellP M (n + 1) ≤ 1 / 2 ^ 10
  S5 : Real.log (rseq M 1) / 3 ≤ thetaP M * M
  S7 : 2 * Real.log (16 * M) ≤ √M
  log5 : Real.log 5 ≤ M / 2

/-- `ρ_k = r_{k-1}^{-1/2}`. -/
noncomputable def rhoN (M : ℝ) (k : ℕ) : ℝ := 1 / √(rseq M (k - 1))

/-- `ω_k = (ε U_{k-1})^{-1/2}`. -/
noncomputable def omN (M A : ℝ) (k : ℕ) : ℝ := 1 / √(epsP M A * Useq M (k - 1))

/-- `√(n ln(eM/n) / M)`, so that `LamP M n = n · lamC M n`. -/
noncomputable def lamC (M : ℝ) (n : ℕ) : ℝ := √(n * Real.log (Real.exp 1 * M / n) / M)

theorem rhoN_nonneg (M : ℝ) (k : ℕ) : 0 ≤ rhoN M k := one_div_sqrt_nonneg _

theorem omN_nonneg (M A : ℝ) (k : ℕ) : 0 ≤ omN M A k := one_div_sqrt_nonneg _

theorem zP_eq (M A : ℝ) (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    zP M A d k = rhoN M k + omN M A k + ellP M d := by
  unfold zP rhoN omN; split_ifs with h
  · omega
  · rfl

theorem zP_one (M A : ℝ) (d : ℕ) : zP M A d 1 = thetaP M + ellP M d := by
  unfold zP; split_ifs with h
  · rfl
  · omega

theorem theta_le_epsP (M A : ℝ) : thetaP M ≤ epsP M A := le_max_left _ _

theorem invA_le_epsP (M A : ℝ) : 1 / A ≤ epsP M A := le_max_right _ _

namespace Small

variable {M A : ℝ} {n : ℕ} (S : Small M A n)
include S

theorem A_pos : 0 < A := by linarith [S.A_big]

theorem θ_pos : 0 < thetaP M := thetaP_pos S.M_pos

theorem θ_cube : thetaP M ^ 3 * rseq M 1 = 1 := thetaP_cube S.M_pos

theorem θ_le_one : thetaP M ≤ 1 := by linarith [S.θ_small]

theorem r1_pos : 0 < rseq M 1 := rseq_pos S.M_pos le_rfl

theorem r_ge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 2 ^ 20 ≤ rseq M k :=
  S.rn.trans (rseq_le_of_le S.nM S.nlog hk hkn le_rfl)

theorem r_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rseq M k := rseq_pos S.M_pos hk

theorem r_le_r1 {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : rseq M k ≤ rseq M 1 :=
  rseq_le_of_le S.nM S.nlog le_rfl hk hkn

theorem U_ge_r1 {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : rseq M 1 ≤ Useq M k := by
  rw [← Useq_one S.M_pos]; exact Useq_le_of_le S.nM S.nlog hk hkn

theorem U_ge_one {k : ℕ} (hkn : k ≤ n) : 1 ≤ Useq M k := by
  rw [← Useq_zero M]; exact Useq_le_of_le S.nM S.nlog (Nat.zero_le k) hkn

theorem eps_pos : 0 < epsP M A := lt_max_of_lt_left S.θ_pos



theorem invA_le : 1 / A ≤ 1 / 2 ^ 10 :=
  one_div_le_one_div_of_le (by norm_num) S.A_big

theorem eps_le_one : epsP M A ≤ 1 :=
  max_le S.θ_le_one (S.invA_le.trans (by norm_num))

theorem eps_le_sum : epsP M A ≤ thetaP M + 1 / A :=
  max_le (by linarith [one_div_pos.mpr S.A_pos]) (by linarith [S.θ_pos])

theorem log_eA_ge_one : 1 ≤ Real.log (Real.exp 1 * A) := by
  rw [Real.log_mul (Real.exp_pos 1).ne' S.A_pos.ne', Real.log_exp]
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ A by linarith [S.A_big])]

theorem invA_le_xi : 1 / A ≤ Real.log (Real.exp 1 * A) / A :=
  div_le_div_of_nonneg_right S.log_eA_ge_one S.A_pos.le

theorem xio_nonneg : 0 ≤ Real.log (Real.exp 1 * A) / A :=
  div_nonneg (by linarith [S.log_eA_ge_one]) S.A_pos.le

theorem epsU_ge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ thetaP M ^ 2 * (epsP M A * Useq M k) := by
  have h1 := theta_le_epsP M A
  have h2 := S.U_ge_r1 hk hkn
  have hθ := S.θ_pos
  have hr := S.r1_pos
  calc (1 : ℝ) = thetaP M ^ 2 * (thetaP M * rseq M 1) := by rw [← S.θ_cube]; ring
    _ ≤ thetaP M ^ 2 * (epsP M A * Useq M k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 h2 hr.le (by linarith)

theorem ell_nonneg : 0 ≤ ellP M (n + 1) := by
  unfold ellP
  apply div_nonneg _ S.M_pos.le
  apply Real.log_nonneg
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem rho_le {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) : rhoN M k ≤ 1 / 2 ^ 10 := by
  have h := S.r_ge (k := k - 1) (by omega) (by omega)
  apply one_div_sqrt_le (by norm_num)
  rw [show (1 / 2 ^ 10 : ℝ) ^ 2 = 1 / 2 ^ 20 by norm_num]
  linarith

theorem om_le_θ {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) : omN M A k ≤ thetaP M :=
  one_div_sqrt_le S.θ_pos.le (S.epsU_ge (k := k - 1) (by omega) (by omega))

theorem θ_sq_le_rho {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) : thetaP M ^ 2 ≤ rhoN M k := by
  have hr := S.r_pos (k := k - 1) (by omega)
  have hle := S.r_le_r1 (k := k - 1) (by omega) (by omega)
  have hθ := S.θ_pos
  apply le_one_div_sqrt hr (sq_nonneg _)
  calc (thetaP M ^ 2) ^ 2 * rseq M (k - 1) = thetaP M * (thetaP M ^ 3 * rseq M (k - 1)) := by
        ring
    _ ≤ thetaP M * (thetaP M ^ 3 * rseq M 1) := by gcongr
    _ = thetaP M := by rw [S.θ_cube, mul_one]
    _ ≤ 1 := S.θ_le_one

theorem z_nonneg (k : ℕ) : 0 ≤ zP M A (n + 1) k := by
  unfold zP
  split_ifs
  · linarith [S.θ_pos, S.ell_nonneg]
  · linarith [one_div_sqrt_nonneg (rseq M (k - 1)),
      one_div_sqrt_nonneg (epsP M A * Useq M (k - 1)), S.ell_nonneg]

theorem z_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) : zP M A (n + 1) k ≤ 3 / 2 ^ 10 := by
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; rw [zP_one]; linarith [S.θ_small, S.ell]
  · rw [zP_eq _ _ _ h]
    linarith [S.rho_le h hkn, S.om_le_θ h hkn, S.θ_small, S.ell]

theorem Y_nonneg : 0 ≤ YP M A n := by
  unfold YP; linarith [S.θ_pos, S.xio_nonneg, S.z_nonneg (n + 1)]

theorem Y_le : YP M A n ≤ 1 / 2 := by
  unfold YP; linarith [S.θ_small, S.xio, S.z_le (k := n + 1) (by omega) le_rfl]

end Small

/-! ## Thresholds and sample sizes -/

theorem tP_one (M A a : ℝ) (d : ℕ) : tP M A a d 1 = a := by simp [tP]

theorem tP_succ (M A a : ℝ) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    tP M A a d (k + 1) = tP M A a d k * (rseq M k * (1 + 20 * zP M A d k)) := by
  unfold tP; rw [prod_Ico_succ_top hk, mul_assoc]

theorem mP_one_eq (M A a : ℝ) (d : ℕ) :
    mP M A a d 1 = ⌈Real.log (rseq M 1) / (3 * a)⌉₊ := by
  unfold mP; split_ifs with h
  · rfl
  · omega

theorem mP_eq (M A a : ℝ) (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    mP M A a d k = ⌈√(epsP M A / (a * tP M A a d k))⌉₊ := by
  unfold mP; split_ifs with h
  · omega
  · rfl

theorem sigma_nonneg (t : ℕ → ℝ) (k : ℕ) : 0 ≤ sigmaS t k :=
  sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem mul_exp_le {R M B P C d : ℝ} (hR : 0 < R) (hRM : Real.log R = M) (hd : 0 < d)
    (h : M + B + Real.log (8 * d) ≤ P / C) : R * Real.exp (B - P / C) ≤ 1 / (8 * d) := by
  have h8 : 0 < 8 * d := by positivity
  calc R * Real.exp (B - P / C) = Real.exp (M + (B - P / C)) := by
        rw [Real.exp_add, ← hRM, Real.exp_log hR]
    _ ≤ Real.exp (-Real.log (8 * d)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (8 * d) := by rw [Real.exp_neg, Real.exp_log h8, one_div]

namespace Small

variable {M A : ℝ} {n : ℕ} (S : Small M A n)
include S

theorem fac_ge {k : ℕ} (hk : 1 ≤ k) :
    rseq M k ≤ rseq M k * (1 + 20 * zP M A (n + 1) k) := by
  have := S.z_nonneg k
  have := S.r_pos hk
  nlinarith

theorem fac_ge' {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ 20 ≤ rseq M k * (1 + 20 * zP M A (n + 1) k) :=
  (S.r_ge hk hkn).trans (S.fac_ge hk)

theorem tP_pos {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k ≤ n + 1) : 0 < tP M A a (n + 1) k := by
  unfold tP
  apply mul_pos ha (prod_pos fun i hi => ?_)
  rw [mem_Ico] at hi
  have := S.fac_ge' (k := i) hi.1 (by omega)
  linarith

theorem tP_ge_U {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ n) :
    a * Useq M j ≤ tP M A a (n + 1) (j + 1) := by
  induction j with
  | zero => simp [tP, Useq_zero]
  | succ j ih =>
    have ih := ih (by omega)
    rw [tP_succ _ _ _ _ (by omega : 1 ≤ j + 1), Useq_succ S.M_pos]
    have h1 := S.fac_ge (k := j + 1) (by omega)
    have h2 := S.r_pos (k := j + 1) (by omega)
    calc a * (rseq M (j + 1) * Useq M j) = (a * Useq M j) * rseq M (j + 1) := by ring
      _ ≤ tP M A a (n + 1) (j + 1) * (rseq M (j + 1) * (1 + 20 * zP M A (n + 1) (j + 1))) :=
          mul_le_mul ih h1 h2.le (S.tP_pos ha (by omega)).le

theorem tP_ge_U' {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    a * Useq M (k - 1) ≤ tP M A a (n + 1) k := by
  have := S.tP_ge_U ha (j := k - 1) (by omega)
  rwa [Nat.sub_add_cancel hk] at this

theorem a_le_tP {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    a ≤ tP M A a (n + 1) k := by
  have h1 := S.U_ge_one (k := k - 1) (by omega)
  have h2 := S.tP_ge_U' ha hk hkn
  nlinarith

theorem r_mul_tP_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    rseq M k * tP M A a (n + 1) k ≤ tP M A a (n + 1) (k + 1) := by
  rw [tP_succ _ _ _ _ hk]
  have h1 := S.fac_ge (k := k) hk
  have h2 := S.tP_pos ha (k := k) (by omega)
  nlinarith

theorem tP_le_succ {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    tP M A a (n + 1) k ≤ tP M A a (n + 1) (k + 1) := by
  have h1 := S.r_mul_tP_le ha hk hkn
  have h2 := S.r_ge hk hkn
  have h3 := S.tP_pos ha (k := k) (by omega)
  nlinarith

theorem tP_last (a : ℝ) : tP M A a (n + 1) (n + 1) =
    a * Useq M n * ∏ k ∈ Icc 1 n, (1 + 20 * zP M A (n + 1) k) := by
  unfold tP
  rw [prod_mul_distrib, Useq_eq_prod S.M_pos, Finset.Ico_add_one_right_eq_Icc, mul_assoc]

theorem a_le_cube {a : ℝ} (ha : 0 < a) : a ≤ thetaP M ^ 3 * tP M A a (n + 1) (n + 1) := by
  have h1 := S.tP_ge_U' ha (k := n + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at h1
  have h2 := S.U_ge_r1 S.n1 le_rfl
  have hθ := S.θ_pos
  calc a = thetaP M ^ 3 * (a * rseq M 1) := by linear_combination (-a) * S.θ_cube
    _ ≤ thetaP M ^ 3 * tP M A a (n + 1) (n + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

theorem sigma_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    sigmaS (tP M A a (n + 1)) k ≤ 2 * rhoN M k := by
  have htk := S.tP_pos ha hkn
  have hdbl : ∀ i, 1 ≤ i → i < k - 1 →
      2 * √(tP M A a (n + 1) i / tP M A a (n + 1) k) ≤
        √(tP M A a (n + 1) (i + 1) / tP M A a (n + 1) k) := by
    intro i hi1 hi2
    have hti := S.tP_pos ha (k := i) (by omega)
    have hti1 := S.tP_pos ha (k := i + 1) (by omega)
    have hr := S.r_mul_tP_le ha (k := i) hi1 (by omega)
    have hr2 := S.r_ge (k := i) hi1 (by omega)
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    rw [show (2 : ℝ) ^ 2 * (tP M A a (n + 1) i / tP M A a (n + 1) k) =
      (4 * tP M A a (n + 1) i) / tP M A a (n + 1) k by ring]
    apply div_le_div_of_nonneg_right _ htk.le
    nlinarith
  have key := sum_Ico_le_two_mul_last
    (f := fun l => √(tP M A a (n + 1) l / tP M A a (n + 1) k)) (a := 1) (b := k - 1)
    (by omega) (fun i => Real.sqrt_nonneg _) hdbl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at key
  unfold sigmaS
  refine key.trans ?_
  have hrel := S.r_mul_tP_le ha (k := k - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hrel
  have hr := S.r_pos (k := k - 1) (by omega)
  have htk1 := S.tP_pos ha (k := k - 1) (by omega)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold rhoN
  rw [show (1 : ℝ) / √(rseq M (k - 1)) = √(1 / rseq M (k - 1)) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ htk hr]
  linarith

theorem inv_m_t_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    1 / ((mP M A a (n + 1) k : ℝ) * tP M A a (n + 1) k) ≤ omN M A k := by
  have htpos := S.tP_pos ha hkn
  have hU := S.tP_ge_U' ha (by omega : 1 ≤ k) hkn
  have hε := S.eps_pos
  have hUpos := Useq_pos M (k - 1)
  have hm : √(epsP M A / (a * tP M A a (n + 1) k)) ≤ (mP M A a (n + 1) k : ℝ) := by
    rw [mP_eq _ _ _ _ hk]; exact Nat.le_ceil _
  have hq0 := Real.sqrt_nonneg (epsP M A / (a * tP M A a (n + 1) k))
  have hq2 : √(epsP M A / (a * tP M A a (n + 1) k)) ^ 2 = epsP M A / (a * tP M A a (n + 1) k) :=
    Real.sq_sqrt (by positivity)
  have hεU : 0 < epsP M A * Useq M (k - 1) := by positivity
  unfold omN
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hεU)
  have hm0 : 0 ≤ (mP M A a (n + 1) k : ℝ) := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : √(epsP M A / (a * tP M A a (n + 1) k)) ^ 2 * tP M A a (n + 1) k ^ 2 ≤
      ((mP M A a (n + 1) k : ℝ) * tP M A a (n + 1) k) ^ 2 := by
    rw [mul_pow]; gcongr
  have h2 : epsP M A * Useq M (k - 1) ≤
      √(epsP M A / (a * tP M A a (n + 1) k)) ^ 2 * tP M A a (n + 1) k ^ 2 := by
    rw [hq2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hU (mul_nonneg hε.le htpos.le)]
  linarith

theorem m_eps_le {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n + 1) :
    (mP M A a (n + 1) k : ℝ) * (a / epsP M A) ≤ omN M A k + rhoN M k := by
  have htpos := S.tP_pos ha hkn
  have hU := S.tP_ge_U' ha (by omega : 1 ≤ k) hkn
  have hε := S.eps_pos
  have hUpos := Useq_pos M (k - 1)
  have hq0 := Real.sqrt_nonneg (epsP M A / (a * tP M A a (n + 1) k))
  have hq2 : √(epsP M A / (a * tP M A a (n + 1) k)) ^ 2 = epsP M A / (a * tP M A a (n + 1) k) :=
    Real.sq_sqrt (by positivity)
  have hεU : 0 < epsP M A * Useq M (k - 1) := by positivity
  have hm : (mP M A a (n + 1) k : ℝ) < √(epsP M A / (a * tP M A a (n + 1) k)) + 1 := by
    rw [mP_eq _ _ _ _ hk]; exact Nat.ceil_lt_add_one hq0
  have hqa : √(epsP M A / (a * tP M A a (n + 1) k)) * (a / epsP M A) ≤ omN M A k := by
    unfold omN
    apply le_one_div_sqrt hεU (by positivity)
    rw [mul_pow, hq2]
    have e : epsP M A / (a * tP M A a (n + 1) k) * (a / epsP M A) ^ 2 *
        (epsP M A * Useq M (k - 1)) = a * Useq M (k - 1) / tP M A a (n + 1) k := by
      field_simp
    rw [e, div_le_one htpos]
    exact hU
  have haε : a / epsP M A ≤ thetaP M ^ 2 := by
    rw [div_le_iff₀ hε]
    have h1 := theta_le_epsP M A
    have h2 := S.θ_pos
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (thetaP M))]
  have hρ := S.θ_sq_le_rho hk hkn
  have hae : 0 ≤ a / epsP M A := by positivity
  calc (mP M A a (n + 1) k : ℝ) * (a / epsP M A)
      ≤ (√(epsP M A / (a * tP M A a (n + 1) k)) + 1) * (a / epsP M A) :=
        mul_le_mul_of_nonneg_right hm.le hae
    _ = √(epsP M A / (a * tP M A a (n + 1) k)) * (a / epsP M A) + a / epsP M A := by ring
    _ ≤ omN M A k + rhoN M k := by linarith

theorem Cstage_pos {a : ℝ} (ha : 0 < a) {k : ℕ} (hkn : k ≤ n + 1) :
    0 < Cstage (tP M A a (n + 1)) (mP M A a (n + 1) k) k := by
  have htk := S.tP_pos ha hkn
  have hσ := sigma_nonneg (tP M A a (n + 1)) k
  have hi : 0 ≤ 1 / ((mP M A a (n + 1) k : ℝ) * tP M A a (n + 1) k) := by positivity
  unfold Cstage
  exact mul_pos (mul_pos htk (Real.exp_pos _)) (by linarith)

theorem Cstage_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    Cstage (tP M A a (n + 1)) (mP M A a (n + 1) k) k ≤
      tP M A a (n + 1) k * (1 + 7 * (rhoN M k + omN M A k)) := by
  have htk := S.tP_pos ha hkn
  have hσ0 := sigma_nonneg (tP M A a (n + 1)) k
  have hσ := S.sigma_le ha hk hkn
  have hρ := S.rho_le hk hkn
  have hρ0 := rhoN_nonneg M k
  have hω := S.om_le_θ hk hkn
  have hω0 := omN_nonneg M A k
  have hθ := S.θ_small
  have hinv := S.inv_m_t_le ha hk hkn
  have hinv0 : 0 ≤ 1 / ((mP M A a (n + 1) k : ℝ) * tP M A a (n + 1) k) := by positivity
  have e1 : Real.exp (sigmaS (tP M A a (n + 1)) k) ≤ 1 + 4 * rhoN M k :=
    (exp_le_one_add_two_mul hσ0 (by linarith)).trans (by linarith)
  have e2 : 1 + sigmaS (tP M A a (n + 1)) k + 1 / ((mP M A a (n + 1) k : ℝ) *
      tP M A a (n + 1) k) ≤ 1 + 2 * rhoN M k + omN M A k := by linarith
  have e3 : (1 + 4 * rhoN M k) * (1 + 2 * rhoN M k + omN M A k) ≤
      1 + 7 * (rhoN M k + omN M A k) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 8 * rhoN M k + 4 * omN M A k ≤ 1 by linarith) hρ0]
  unfold Cstage
  calc tP M A a (n + 1) k * Real.exp (sigmaS (tP M A a (n + 1)) k) *
        (1 + sigmaS (tP M A a (n + 1)) k + 1 / ((mP M A a (n + 1) k : ℝ) * tP M A a (n + 1) k))
      ≤ tP M A a (n + 1) k * (1 + 4 * rhoN M k) * (1 + 2 * rhoN M k + omN M A k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 htk.le) e2 (by linarith)
          (mul_nonneg htk.le (by linarith))
    _ = tP M A a (n + 1) k * ((1 + 4 * rhoN M k) * (1 + 2 * rhoN M k + omN M A k)) := by ring
    _ ≤ tP M A a (n + 1) k * (1 + 7 * (rhoN M k + omN M A k)) :=
        mul_le_mul_of_nonneg_left e3 htk.le

theorem Bstage_le {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n + 1) :
    Bstage (4 * a / epsP M A) M (mP M A a (n + 1) k) ≤
      Real.log 4.4 + 8 * (rhoN M k + omN M A k) * M := by
  have h1 := S.m_eps_le ha hcube hk hkn
  have hε := S.eps_pos
  have h0 : 0 ≤ (mP M A a (n + 1) k : ℝ) * (a / epsP M A) := by positivity
  have hX : Real.log 5 + M / 2 ≤ M := by linarith [S.log5]
  have hX0 : 0 ≤ Real.log 5 + M / 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); linarith [S.M_pos]
  unfold Bstage
  have e : 2 * (mP M A a (n + 1) k : ℝ) * (4 * a / epsP M A) * (Real.log 5 + M / 2) =
      8 * ((mP M A a (n + 1) k : ℝ) * (a / epsP M A)) * (Real.log 5 + M / 2) := by ring
  rw [e]
  have : 8 * ((mP M A a (n + 1) k : ℝ) * (a / epsP M A)) * (Real.log 5 + M / 2) ≤
      8 * (rhoN M k + omN M A k) * M :=
    mul_le_mul (by linarith) hX hX0 (by linarith [rhoN_nonneg M k, omN_nonneg M A k])
  linarith

theorem log8_eq : ellP M (n + 1) * M = Real.log (8 * ((n + 1 : ℕ) : ℝ)) :=
  div_mul_cancel₀ _ S.M_pos.ne'

theorem log44_le : Real.log 4.4 ≤ Real.log (8 * ((n + 1 : ℕ) : ℝ)) := by
  apply Real.log_le_log (by norm_num)
  have : (1 : ℝ) ≤ n := by exact_mod_cast S.n1
  push_cast; linarith

/-! ### Middle stages -/

theorem stage_gap {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Cstage (tP M A a (n + 1)) (mP M A a (n + 1) k) k ≤
      tP M A a (n + 1) (k + 1) - tP M A a (n + 1) 1 := by
  have h1 := S.Cstage_le ha hk (by omega)
  have h2 := S.r_mul_tP_le ha (by omega : 1 ≤ k) hkn
  have h3 := S.r_ge (by omega : 1 ≤ k) hkn
  have h4 := S.a_le_tP ha (k := k) (by omega) (by omega)
  have htk := S.tP_pos ha (k := k) (by omega)
  have hρ := S.rho_le hk (by omega)
  have hω := S.om_le_θ hk (by omega)
  have hθ := S.θ_small
  rw [tP_one]
  have h5 : tP M A a (n + 1) k * (1 + 7 * (rhoN M k + omN M A k)) ≤
      tP M A a (n + 1) k * 2 := mul_le_mul_of_nonneg_left (by linarith) htk.le
  nlinarith [mul_le_mul_of_nonneg_right h3 htk.le]

theorem psi_stage_ge {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    tP M A a (n + 1) k * (1 + 20 * zP M A (n + 1) k) * M ≤
      psi (tP M A a (n + 1) (k + 1)) a := by
  have hU := S.tP_ge_U ha (j := k) hkn
  have ht1 := S.tP_pos ha (k := k + 1) (by omega)
  have hlogU : Real.log (Useq M k) ≤ Real.log (tP M A a (n + 1) (k + 1) / a) :=
    Real.log_le_log (Useq_pos M k) (by rw [le_div_iff₀ ha]; linarith)
  have hrU := rseq_mul_log_Useq_sub_one M (k := k) hk
  calc tP M A a (n + 1) k * (1 + 20 * zP M A (n + 1) k) * M
      = tP M A a (n + 1) k * (1 + 20 * zP M A (n + 1) k) *
          (rseq M k * (Real.log (Useq M k) - 1)) := by rw [hrU]
    _ = tP M A a (n + 1) (k + 1) * (Real.log (Useq M k) - 1) := by
        rw [tP_succ _ _ _ _ hk]; ring
    _ ≤ tP M A a (n + 1) (k + 1) * (Real.log (tP M A a (n + 1) (k + 1) / a) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht1.le
    _ ≤ psi (tP M A a (n + 1) (k + 1)) a := psi_ge_mul ha

theorem stage_exp {R : ℝ} (hR : 0 < R) (hRM : Real.log R = M) {a : ℝ} (ha : 0 < a)
    (hcube : a ≤ thetaP M ^ 3) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    R * Real.exp (Bstage (4 * tP M A a (n + 1) 1 / epsP M A) M (mP M A a (n + 1) k) -
      psi (tP M A a (n + 1) (k + 1)) (tP M A a (n + 1) 1) /
        Cstage (tP M A a (n + 1)) (mP M A a (n + 1) k) k) ≤ 1 / (8 * ((n + 1 : ℕ) : ℝ)) := by
  rw [tP_one]
  apply mul_exp_le hR hRM (by positivity)
  have hC := S.Cstage_le ha hk (by omega)
  have hCpos := S.Cstage_pos ha (k := k) (by omega)
  have hB := S.Bstage_le ha hcube hk (by omega)
  have hl8 := S.log8_eq
  have h44 := S.log44_le
  have hpsi := S.psi_stage_ge ha (by omega : 1 ≤ k) hkn
  have hz := zP_eq M A (n + 1) hk
  have hρ := S.rho_le hk (by omega)
  have hω := S.om_le_θ hk (by omega)
  have hρ0 := rhoN_nonneg M k
  have hω0 := omN_nonneg M A k
  have hθ := S.θ_small
  have hl := S.ell
  have hl0 := S.ell_nonneg
  have hM := S.M_pos
  have htk := S.tP_pos ha (k := k) (by omega)
  rw [le_div_iff₀ hCpos]
  have hU1 : M + Bstage (4 * a / epsP M A) M (mP M A a (n + 1) k) +
      Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤
      M * (1 + 8 * (rhoN M k + omN M A k) + 2 * ellP M (n + 1)) := by nlinarith
  have hpoly : (1 + 8 * (rhoN M k + omN M A k) + 2 * ellP M (n + 1)) *
      (1 + 7 * (rhoN M k + omN M A k)) ≤ 1 + 20 * zP M A (n + 1) k := by
    rw [hz]; nlinarith
  have hU0 : 0 ≤ M * (1 + 8 * (rhoN M k + omN M A k) + 2 * ellP M (n + 1)) := by positivity
  calc (M + Bstage (4 * a / epsP M A) M (mP M A a (n + 1) k) +
        Real.log (8 * ((n + 1 : ℕ) : ℝ))) * Cstage (tP M A a (n + 1)) (mP M A a (n + 1) k) k
      ≤ M * (1 + 8 * (rhoN M k + omN M A k) + 2 * ellP M (n + 1)) *
          (tP M A a (n + 1) k * (1 + 7 * (rhoN M k + omN M A k))) :=
        mul_le_mul hU1 hC hCpos.le hU0
    _ = tP M A a (n + 1) k * M * ((1 + 8 * (rhoN M k + omN M A k) + 2 * ellP M (n + 1)) *
          (1 + 7 * (rhoN M k + omN M A k))) := by ring
    _ ≤ tP M A a (n + 1) k * M * (1 + 20 * zP M A (n + 1) k) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = tP M A a (n + 1) k * (1 + 20 * zP M A (n + 1) k) * M := by ring
    _ ≤ psi (tP M A a (n + 1) (k + 1)) a := hpsi

end Small

namespace Small

variable {M A : ℝ} {n : ℕ} (S : Small M A n)
include S

/-! ### The first stage -/

theorem r1_ge : 2 ^ 20 ≤ rseq M 1 := (S.rn).trans (S.r_le_r1 S.n1 le_rfl)

theorem pow_m1_le {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) :
    (1 - a) ^ (mP M A a (n + 1) 1) ≤ thetaP M := by
  have hθ := S.θ_pos
  have hθ1 := S.θ_le_one
  have ha1 : a ≤ 1 := by
    have : thetaP M ^ 3 ≤ 1 := pow_le_one₀ hθ.le hθ1
    linarith
  have hm : Real.log (rseq M 1) / (3 * a) ≤ (mP M A a (n + 1) 1 : ℝ) := by
    rw [mP_one_eq]; exact Nat.le_ceil _
  have ham : Real.log (rseq M 1) / 3 ≤ a * (mP M A a (n + 1) 1 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm ha.le
    have e : a * (Real.log (rseq M 1) / (3 * a)) = Real.log (rseq M 1) / 3 := by
      field_simp
    linarith
  calc (1 - a) ^ (mP M A a (n + 1) 1) ≤ (Real.exp (-a)) ^ (mP M A a (n + 1) 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) _
    _ = Real.exp (-(a * (mP M A a (n + 1) 1 : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log (thetaP M)) := by
        apply Real.exp_le_exp.mpr
        rw [log_thetaP S.M_pos]
        linarith
    _ = thetaP M := Real.exp_log hθ

theorem Cfirst_bounds {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) :
    0 < Cfirst a (mP M A a (n + 1) 1) ∧
      Cfirst a (mP M A a (n + 1) 1) ≤ a * (1 + 2 * thetaP M) := by
  have hp := S.pow_m1_le ha hcube
  have hθ := S.θ_small
  have hθ0 := S.θ_pos
  have hden : 1 - thetaP M ≤ 1 - (1 - a) ^ (mP M A a (n + 1) 1) := by linarith
  have hden0 : 0 < 1 - (1 - a) ^ (mP M A a (n + 1) 1) := by linarith
  unfold Cfirst
  refine ⟨div_pos ha hden0, ?_⟩
  rw [div_le_iff₀ hden0]
  have hpos : 0 ≤ a * (1 + 2 * thetaP M) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hden hpos,
    mul_nonneg (mul_nonneg ha.le hθ0.le) (show 0 ≤ 1 - 2 * thetaP M by linarith)]

omit S in
theorem tP_two (a : ℝ) :
    tP M A a (n + 1) 2 = a * (rseq M 1 * (1 + 20 * zP M A (n + 1) 1)) := by
  show tP M A a (n + 1) (1 + 1) = _
  rw [tP_succ _ _ _ _ le_rfl, tP_one]

theorem a_div_θsq (a : ℝ) : a / thetaP M ^ 2 = a * thetaP M * rseq M 1 := by
  rw [div_eq_iff (pow_ne_zero 2 S.θ_pos.ne')]
  linear_combination (-a) * S.θ_cube

theorem first_gap {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) :
    Cfirst (tP M A a (n + 1) 1) (mP M A a (n + 1) 1) ≤
      tP M A a (n + 1) 2 - tP M A a (n + 1) 1 / thetaP M ^ 2 - tP M A a (n + 1) 1 := by
  rw [tP_one, tP_two, S.a_div_θsq]
  have hC := (S.Cfirst_bounds ha hcube).2
  have hr := S.r1_ge
  have hz := zP_one M A (n + 1)
  have hl0 := S.ell_nonneg
  have hθ := S.θ_small
  have hθ0 := S.θ_pos
  have h1 : 0 ≤ a * rseq M 1 * (20 * zP M A (n + 1) 1 - thetaP M) :=
    mul_nonneg (mul_nonneg ha.le (by linarith)) (by rw [hz]; linarith)
  have h2 : 2 ^ 20 * a ≤ a * rseq M 1 := by nlinarith
  have h3 : a * thetaP M ≤ a := by nlinarith
  nlinarith

theorem Bfirst_le {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3) :
    Bfirst a (thetaP M ^ 2) M (mP M A a (n + 1) 1) ≤ Real.log 4.4 + 5 * thetaP M * M := by
  have hθ0 := S.θ_pos
  have hθ := S.θ_small
  have hsq : √(thetaP M ^ 2) = thetaP M := Real.sqrt_sq hθ0.le
  have hL0 : 0 ≤ Real.log (rseq M 1) := Real.log_nonneg (by linarith [S.r1_ge])
  have hm : (mP M A a (n + 1) 1 : ℝ) < Real.log (rseq M 1) / (3 * a) + 1 := by
    rw [mP_one_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hma : (mP M A a (n + 1) 1 : ℝ) * a ≤ Real.log (rseq M 1) / 3 + a := by
    have h := mul_lt_mul_of_pos_right hm ha
    have e : (Real.log (rseq M 1) / (3 * a) + 1) * a = Real.log (rseq M 1) / 3 + a := by
      field_simp
    linarith
  have ha2 : a ≤ 1 / 2 := by
    have : thetaP M ^ 3 ≤ thetaP M := pow_le_of_le_one hθ0.le S.θ_le_one (by norm_num)
    linarith
  have hθe : thetaP M * Real.exp ((mP M A a (n + 1) 1 : ℝ) * a) ≤ 2 := by
    rw [show thetaP M * Real.exp ((mP M A a (n + 1) 1 : ℝ) * a) =
      Real.exp (Real.log (thetaP M) + (mP M A a (n + 1) 1 : ℝ) * a) by
        rw [Real.exp_add, Real.exp_log hθ0]]
    rw [log_thetaP S.M_pos]
    calc Real.exp (-(Real.log (rseq M 1) / 3) + (mP M A a (n + 1) 1 : ℝ) * a)
        ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + 2 * a := exp_le_one_add_two_mul ha.le ha2
      _ ≤ 2 := by linarith
  have hX : Real.log 5 + M / 2 ≤ M := by linarith [S.log5]
  have hX0 : 0 ≤ Real.log 5 + M / 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); linarith [S.M_pos]
  have hS5 := S.S5
  unfold Bfirst
  rw [hsq, Real.log_div (by norm_num) hθ0.ne', log_thetaP S.M_pos]
  have h4 : 2 * thetaP M ^ 2 * Real.exp ((mP M A a (n + 1) 1 : ℝ) * a) * (Real.log 5 + M / 2)
      ≤ 4 * thetaP M * M := by
    calc 2 * thetaP M ^ 2 * Real.exp ((mP M A a (n + 1) 1 : ℝ) * a) * (Real.log 5 + M / 2)
        = 2 * thetaP M * (thetaP M * Real.exp ((mP M A a (n + 1) 1 : ℝ) * a)) *
            (Real.log 5 + M / 2) := by ring
      _ ≤ 2 * thetaP M * 2 * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθe (by positivity)) hX hX0 (by positivity)
      _ = 4 * thetaP M * M := by ring
  linarith

theorem psi_first_ge {a : ℝ} (ha : 0 < a) :
    a * M * (1 + 19 * zP M A (n + 1) 1) ≤
      psi (tP M A a (n + 1) 2 - tP M A a (n + 1) 1 / thetaP M ^ 2) (tP M A a (n + 1) 1) := by
  rw [tP_one, tP_two, S.a_div_θsq]
  have hr := S.r1_ge
  have hr0 := S.r1_pos
  have hz := zP_one M A (n + 1)
  have hl0 := S.ell_nonneg
  have hθ0 := S.θ_pos
  have hrU := rseq_mul_log_Useq_sub_one M (k := 1) le_rfl
  rw [Useq_one S.M_pos] at hrU
  have hs : a * (rseq M 1 * (1 + 20 * zP M A (n + 1) 1)) - a * thetaP M * rseq M 1 =
      a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) := by ring
  rw [hs]
  have hq : 1 ≤ 1 + 20 * zP M A (n + 1) 1 - thetaP M := by rw [hz]; linarith
  have hlog : Real.log (rseq M 1) ≤
      Real.log (a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) / a) := by
    apply Real.log_le_log hr0
    rw [le_div_iff₀ ha]
    nlinarith [mul_nonneg (mul_nonneg ha.le hr0.le) (show 0 ≤ 1 + 20 * zP M A (n + 1) 1 - thetaP M - 1 by linarith)]
  have hs0 : 0 ≤ a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) := by positivity
  calc a * M * (1 + 19 * zP M A (n + 1) 1)
      ≤ a * M * (1 + 20 * zP M A (n + 1) 1 - thetaP M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity [S.M_pos])
        rw [hz]; linarith [S.θ_small]
    _ = a * (1 + 20 * zP M A (n + 1) 1 - thetaP M) *
          (rseq M 1 * (Real.log (rseq M 1) - 1)) := by rw [hrU]; ring
    _ = a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) *
          (Real.log (rseq M 1) - 1) := by ring
    _ ≤ a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) *
          (Real.log (a * rseq M 1 * (1 + 20 * zP M A (n + 1) 1 - thetaP M) / a) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hs0
    _ ≤ _ := psi_ge_mul ha

theorem first_exp {R : ℝ} (hR : 0 < R) (hRM : Real.log R = M) {a : ℝ} (ha : 0 < a)
    (hcube : a ≤ thetaP M ^ 3) :
    R * Real.exp (Bfirst (tP M A a (n + 1) 1) (thetaP M ^ 2) M (mP M A a (n + 1) 1) -
      psi (tP M A a (n + 1) 2 - tP M A a (n + 1) 1 / thetaP M ^ 2) (tP M A a (n + 1) 1) /
        Cfirst (tP M A a (n + 1) 1) (mP M A a (n + 1) 1)) ≤ 1 / (8 * ((n + 1 : ℕ) : ℝ)) := by
  have hpsi := S.psi_first_ge ha
  rw [tP_one] at hpsi ⊢
  apply mul_exp_le hR hRM (by positivity)
  obtain ⟨hC0, hC⟩ := S.Cfirst_bounds ha hcube
  have hB := S.Bfirst_le ha hcube
  have hl8 := S.log8_eq
  have h44 := S.log44_le
  have hz := zP_one M A (n + 1)
  have hθ := S.θ_small
  have hθ0 := S.θ_pos
  have hl := S.ell
  have hl0 := S.ell_nonneg
  have hM := S.M_pos
  rw [le_div_iff₀ hC0]
  have hU1 : M + Bfirst a (thetaP M ^ 2) M (mP M A a (n + 1) 1) +
      Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ M * (1 + 5 * thetaP M + 2 * ellP M (n + 1)) := by
    nlinarith
  have hU0 : 0 ≤ M * (1 + 5 * thetaP M + 2 * ellP M (n + 1)) := by positivity
  have hpoly : (1 + 5 * thetaP M + 2 * ellP M (n + 1)) * (1 + 2 * thetaP M) ≤
      1 + 19 * zP M A (n + 1) 1 := by rw [hz]; nlinarith
  calc (M + Bfirst a (thetaP M ^ 2) M (mP M A a (n + 1) 1) +
        Real.log (8 * ((n + 1 : ℕ) : ℝ))) * Cfirst a (mP M A a (n + 1) 1)
      ≤ M * (1 + 5 * thetaP M + 2 * ellP M (n + 1)) * (a * (1 + 2 * thetaP M)) :=
        mul_le_mul hU1 hC hC0.le hU0
    _ = a * M * ((1 + 5 * thetaP M + 2 * ellP M (n + 1)) * (1 + 2 * thetaP M)) := by ring
    _ ≤ a * M * (1 + 19 * zP M A (n + 1) 1) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ _ := hpsi

end Small

namespace Small

variable {M A : ℝ} {n : ℕ} (S : Small M A n)
include S

/-! ### The output stage -/

theorem z_last_eq : zP M A (n + 1) (n + 1) =
    rhoN M (n + 1) + omN M A (n + 1) + ellP M (n + 1) :=
  zP_eq M A (n + 1) (by have := S.n1; omega)

theorem td_le {α a : ℝ} (hα : 0 < α)
    (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    tP M A a (n + 1) (n + 1) ≤ α * (1 - YP M A n) := by
  have hβ : A / M ≤ 1 := (div_le_one S.M_pos).mpr S.AM
  have hY := S.Y_le
  have h0 : 0 ≤ α * (1 - YP M A n) := mul_nonneg hα.le (by linarith)
  calc tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n) := htd
    _ = A / M * (α * (1 - YP M A n)) := by ring
    _ ≤ 1 * (α * (1 - YP M A n)) := mul_le_mul_of_nonneg_right hβ h0
    _ = α * (1 - YP M A n) := one_mul _

theorem td_le_alpha {α a : ℝ} (hα : 0 < α)
    (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    tP M A a (n + 1) (n + 1) ≤ α := by
  have h := S.td_le hα htd
  have hY := S.Y_nonneg
  nlinarith

theorem a_eps2_le {α a : ℝ} (hα : 0 < α) (ha : 0 < a)
    (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    4096 * a / epsP M A ^ 2 ≤ 4096 * (thetaP M * α) := by
  have h1 := S.a_le_cube ha
  have h2 := S.td_le_alpha hα htd
  have hε := S.eps_pos
  have hθε := theta_le_epsP M A
  have hθ := S.θ_pos
  rw [div_le_iff₀ (by positivity)]
  have h3 : a ≤ thetaP M ^ 3 * α :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : thetaP M ^ 2 ≤ epsP M A ^ 2 := pow_le_pow_left₀ hθ.le hθε 2
  have h5 : thetaP M ^ 3 * α ≤ thetaP M * α * epsP M A ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hθ.le hα.le)
    nlinarith
  nlinarith

theorem a0_le {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (hA : Real.log (α * R) = A) :
    (1 + 3 * epsP M A) / (epsP M A * R) ≤ α / A := by
  have hAp := S.A_pos
  have hε := S.eps_pos
  have hε1 := S.eps_le_one
  have hαR : α * R = Real.exp A := by rw [← hA, Real.exp_log (mul_pos hα hR)]
  have hexp : A ^ 3 / 6 ≤ Real.exp A := by
    have := Real.pow_div_factorial_le_exp A hAp.le 3
    norm_num [Nat.factorial] at this
    linarith
  have hεA : 1 ≤ epsP M A * A := by
    have := invA_le_epsP M A
    rwa [div_le_iff₀ hAp] at this
  have hAb := S.A_big
  rw [div_le_div_iff₀ (by positivity) hAp]
  calc (1 + 3 * epsP M A) * A ≤ 4 * A := by nlinarith
    _ ≤ A ^ 2 / 6 := by nlinarith
    _ ≤ (epsP M A * A) * (A ^ 2 / 6) := le_mul_of_one_le_left (by positivity) hεA
    _ = epsP M A * (A ^ 3 / 6) := by ring
    _ ≤ epsP M A * Real.exp A := mul_le_mul_of_nonneg_left hexp hε.le
    _ = α * (epsP M A * R) := by rw [← hαR]; ring

theorem out_gap {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (hA : Real.log (α * R) = A) {a : ℝ}
    (ha : 0 < a) (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    Cstage (tP M A a (n + 1)) (mP M A a (n + 1) (n + 1)) (n + 1) ≤
      (α - 4096 * tP M A a (n + 1) 1 / epsP M A ^ 2) -
        (1 + 3 * epsP M A) / (epsP M A * R) := by
  rw [tP_one]
  have hC := S.Cstage_le ha (k := n + 1) (by have := S.n1; omega) le_rfl
  have htd' := S.td_le hα htd
  have hae := S.a_eps2_le hα ha htd
  have ha0 := S.a0_le hR hα hA
  have hY := S.Y_le
  have hY0 := S.Y_nonneg
  have hz := S.z_last_eq
  have hρ0 := rhoN_nonneg M (n + 1)
  have hω0 := omN_nonneg M A (n + 1)
  have hl0 := S.ell_nonneg
  have hxi := S.invA_le_xi
  have hAp := S.A_pos
  have hw0 : 0 ≤ 1 + 7 * (rhoN M (n + 1) + omN M A (n + 1)) := by linarith
  have h1 : tP M A a (n + 1) (n + 1) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) ≤
      α * (1 - YP M A n) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) :=
    mul_le_mul_of_nonneg_right htd' hw0
  have h2 : α * (1 - YP M A n) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) ≤
      α * (1 - YP M A n + 7 * (rhoN M (n + 1) + omN M A (n + 1))) := by
    have : 0 ≤ α * (YP M A n * (rhoN M (n + 1) + omN M A (n + 1))) := by positivity
    nlinarith
  have h3 : α * (1 - YP M A n + 7 * (rhoN M (n + 1) + omN M A (n + 1))) ≤
      α * (1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A)) := by
    apply mul_le_mul_of_nonneg_left _ hα.le
    unfold YP; rw [hz]; linarith
  have h4 : α * (1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A)) ≤
      α - 4096 * (thetaP M * α) - α / A := by
    have hθ := S.θ_pos
    have e : α / A = α * (1 / A) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hxi hα.le, mul_nonneg hα.le hθ.le,
      mul_nonneg hα.le (one_div_pos.mpr hAp).le]
  linarith

theorem log_ratio_ge {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (hA : Real.log (α * R) = A) {a : ℝ}
    (ha : 0 < a) (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    A - 4 * Real.log (Real.exp 1 * A) - 8195 * thetaP M * A ≤
      Real.log ((α - 4096 * a / epsP M A ^ 2) / ((1 + 3 * epsP M A) / (epsP M A * R))) - 1 := by
  have hae := S.a_eps2_le hα ha htd
  have hθ := S.θ_small
  have hθ0 := S.θ_pos
  have hε := S.eps_pos
  have hAp := S.A_pos
  have hs : α * (1 - 4096 * thetaP M) ≤ α - 4096 * a / epsP M A ^ 2 := by nlinarith
  have hs0 : 0 < α * (1 - 4096 * thetaP M) := mul_pos hα (by linarith)
  have ha0 : 0 < (1 + 3 * epsP M A) / (epsP M A * R) := by positivity
  rw [Real.log_div (by linarith) ha0.ne']
  have hlogs : Real.log α + Real.log (1 - 4096 * thetaP M) ≤
      Real.log (α - 4096 * a / epsP M A ^ 2) := by
    rw [← Real.log_mul hα.ne' (by linarith)]
    exact Real.log_le_log hs0 hs
  have hloga0 : Real.log ((1 + 3 * epsP M A) / (epsP M A * R)) =
      Real.log (1 + 3 * epsP M A) - (Real.log (epsP M A) + Real.log R) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hε.ne' hR.ne']
  have hAeq : Real.log α + Real.log R = A := by rw [← hA, Real.log_mul hα.ne' hR.ne']
  have h1 : -(2 * (4096 * thetaP M)) ≤ Real.log (1 - 4096 * thetaP M) :=
    neg_two_mul_le_log_one_sub (by positivity) (by linarith)
  have h2 : Real.log (1 + 3 * epsP M A) ≤ 3 * epsP M A := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * epsP M A by positivity)
    linarith
  have h3 : -Real.log A ≤ Real.log (epsP M A) := by
    have := Real.log_le_log (by positivity) (invA_le_epsP M A)
    rwa [one_div, Real.log_inv] at this
  have h4 := S.eps_le_sum
  have h5 : Real.log (Real.exp 1 * A) = 1 + Real.log A := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hAp.ne', Real.log_exp]
  have h6 := S.log_eA_ge_one
  have h7 : 1 / A ≤ 1 := S.invA_le.trans (by norm_num)
  have h8 : thetaP M ≤ thetaP M * A := by nlinarith [S.A_big]
  rw [hloga0]
  nlinarith

theorem psi_out_ge {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (hA : Real.log (α * R) = A) {a : ℝ}
    (ha : 0 < a) (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    α * A * (1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A)) ≤
      psi (α - 4096 * a / epsP M A ^ 2) ((1 + 3 * epsP M A) / (epsP M A * R)) := by
  have hL := S.log_ratio_ge hR hα hA ha htd
  have hae := S.a_eps2_le hα ha htd
  have hθ := S.θ_small
  have hθ0 := S.θ_pos
  have hε := S.eps_pos
  have hAp := S.A_pos
  have hs : α * (1 - 4096 * thetaP M) ≤ α - 4096 * a / epsP M A ^ 2 := by nlinarith
  have hs0 : 0 ≤ α * (1 - 4096 * thetaP M) := mul_nonneg hα.le (by linarith)
  have ha0 : 0 < (1 + 3 * epsP M A) / (epsP M A * R) := by positivity
  have hxi := S.xio
  have hLA : Real.log (Real.exp 1 * A) ≤ A / 2 ^ 20 := by
    rw [div_le_iff₀ hAp] at hxi; linarith
  have hL0 := S.log_eA_ge_one
  have hθA : thetaP M * A ≤ A / 2 ^ 20 := by nlinarith
  have hpos : 0 ≤ A - 4 * Real.log (Real.exp 1 * A) - 8195 * thetaP M * A := by nlinarith
  have hAL : A * (Real.log (Real.exp 1 * A) / A) = Real.log (Real.exp 1 * A) :=
    mul_div_cancel₀ _ hAp.ne'
  have key : A - 16384 * thetaP M * A - 16384 * Real.log (Real.exp 1 * A) ≤
      (1 - 4096 * thetaP M) * (A - 4 * Real.log (Real.exp 1 * A) - 8195 * thetaP M * A) := by
    nlinarith [mul_nonneg hθ0.le (by linarith : (0 : ℝ) ≤ Real.log (Real.exp 1 * A)),
      mul_nonneg (sq_nonneg (thetaP M)) hAp.le, mul_nonneg hθ0.le hAp.le]
  calc α * A * (1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A))
      = α * (A - 16384 * thetaP M * A - 16384 * (A * (Real.log (Real.exp 1 * A) / A))) := by
        ring
    _ = α * (A - 16384 * thetaP M * A - 16384 * Real.log (Real.exp 1 * A)) := by rw [hAL]
    _ ≤ α * ((1 - 4096 * thetaP M) *
          (A - 4 * Real.log (Real.exp 1 * A) - 8195 * thetaP M * A)) :=
        mul_le_mul_of_nonneg_left key hα.le
    _ = α * (1 - 4096 * thetaP M) *
          (A - 4 * Real.log (Real.exp 1 * A) - 8195 * thetaP M * A) := by ring
    _ ≤ (α - 4096 * a / epsP M A ^ 2) *
          (Real.log ((α - 4096 * a / epsP M A ^ 2) /
            ((1 + 3 * epsP M A) / (epsP M A * R))) - 1) :=
        mul_le_mul hs hL hpos (by linarith)
    _ ≤ _ := psi_ge_mul ha0

theorem out_exp {R α : ℝ} (hR : 0 < R) (hRM : Real.log R = M) (hα : 0 < α)
    (hA : Real.log (α * R) = A) {a : ℝ} (ha : 0 < a) (hcube : a ≤ thetaP M ^ 3)
    (htd : tP M A a (n + 1) (n + 1) ≤ α * (A / M) * (1 - YP M A n)) :
    R * Real.exp (Bstage (4 * tP M A a (n + 1) 1 / epsP M A) M (mP M A a (n + 1) (n + 1)) -
      psi (α - 4096 * tP M A a (n + 1) 1 / epsP M A ^ 2) ((1 + 3 * epsP M A) / (epsP M A * R)) /
        Cstage (tP M A a (n + 1)) (mP M A a (n + 1) (n + 1)) (n + 1)) ≤
      1 / (8 * ((n + 1 : ℕ) : ℝ)) := by
  rw [tP_one]
  apply mul_exp_le hR hRM (by positivity)
  have hk : 2 ≤ n + 1 := by have := S.n1; omega
  have hC := S.Cstage_le ha hk le_rfl
  have hCpos := S.Cstage_pos ha (k := n + 1) le_rfl
  have hB := S.Bstage_le ha hcube hk le_rfl
  have hl8 := S.log8_eq
  have h44 := S.log44_le
  have hpsi := S.psi_out_ge hR hα hA ha htd
  have hz := S.z_last_eq
  have hρ := S.rho_le hk le_rfl
  have hω := S.om_le_θ hk le_rfl
  have hρ0 := rhoN_nonneg M (n + 1)
  have hω0 := omN_nonneg M A (n + 1)
  have hθ := S.θ_small
  have hl := S.ell
  have hl0 := S.ell_nonneg
  have hM := S.M_pos
  have hAp := S.A_pos
  have hY := S.Y_le
  have hY0 := S.Y_nonneg
  rw [le_div_iff₀ hCpos]
  have hU1 : M + Bstage (4 * a / epsP M A) M (mP M A a (n + 1) (n + 1)) +
      Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤
      M * (1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) := by nlinarith
  have hU0 : 0 ≤ M * (1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) := by
    positivity
  have hw0 : 0 ≤ 1 + 7 * (rhoN M (n + 1) + omN M A (n + 1)) := by linarith
  have hC' : Cstage (tP M A a (n + 1)) (mP M A a (n + 1) (n + 1)) (n + 1) ≤
      α * (A / M) * (1 - YP M A n) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) :=
    hC.trans (mul_le_mul_of_nonneg_right htd hw0)
  have hP1 : (1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) *
      (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) ≤
      1 + 16 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1) := by nlinarith
  have hP2 : (1 + 16 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) *
      (1 - YP M A n) ≤ 1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A) := by
    have : 0 ≤ (16 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) * YP M A n := by
      positivity
    have e : YP M A n = 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A) +
        20 * (rhoN M (n + 1) + omN M A (n + 1) + ellP M (n + 1)) := by
      unfold YP; rw [hz]
    nlinarith
  have hP : (1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) *
      (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) * (1 - YP M A n) ≤
      1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A) :=
    (mul_le_mul_of_nonneg_right hP1 (by linarith)).trans hP2
  have hMA : M * (A / M) = A := mul_div_cancel₀ A hM.ne'
  have hαA : 0 ≤ α * A := by positivity
  calc (M + Bstage (4 * a / epsP M A) M (mP M A a (n + 1) (n + 1)) +
        Real.log (8 * ((n + 1 : ℕ) : ℝ))) *
        Cstage (tP M A a (n + 1)) (mP M A a (n + 1) (n + 1)) (n + 1)
      ≤ M * (1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) + 2 * ellP M (n + 1)) *
          (α * (A / M) * (1 - YP M A n) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1)))) :=
        mul_le_mul hU1 hC' hCpos.le hU0
    _ = α * (M * (A / M)) * ((1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) +
          2 * ellP M (n + 1)) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) *
          (1 - YP M A n)) := by ring
    _ = α * A * ((1 + 8 * (rhoN M (n + 1) + omN M A (n + 1)) +
          2 * ellP M (n + 1)) * (1 + 7 * (rhoN M (n + 1) + omN M A (n + 1))) *
          (1 - YP M A n)) := by rw [hMA]
    _ ≤ α * A * (1 - 16384 * (thetaP M + Real.log (Real.exp 1 * A) / A)) :=
        mul_le_mul_of_nonneg_left hP hαA
    _ ≤ _ := hpsi

end Small

namespace Small

variable {M A : ℝ} {n : ℕ} (S : Small M A n)
include S

/-! ### The bound on `X1` -/

omit S in
theorem lamC_nonneg : 0 ≤ lamC M n := Real.sqrt_nonneg _

omit S in
theorem LamP_eq : LamP M n = n * lamC M n := rfl

theorem n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := S.n1; omega)

theorem one_le_log_eMn : 1 ≤ Real.log (Real.exp 1 * M / n) := by
  rw [log_exp_one_mul_div S.M_pos S.n_pos]
  have := Real.log_le_log S.n_pos S.nM
  linarith

theorem one_le_nlog : 1 ≤ (n : ℝ) * Real.log (Real.exp 1 * M / n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast S.n1
  exact one_le_mul_of_one_le_of_one_le h1 S.one_le_log_eMn

theorem lamC_sq : lamC M n ^ 2 = n * Real.log (Real.exp 1 * M / n) / M :=
  Real.sq_sqrt (div_nonneg (by linarith [S.one_le_nlog]) S.M_pos.le)

theorem rho_le_c {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) : rhoN M k ≤ lamC M n := by
  apply one_div_sqrt_le lamC_nonneg
  rw [S.lamC_sq]
  have h1 := rseq_ge (M := M) S.n1 S.nM
  have h2 := rseq_le_of_le S.nM S.nlog (i := k - 1) (k := n) (by omega) (by omega) le_rfl
  have hnl := S.one_le_nlog
  have hM := S.M_pos
  have hnl0 : (n : ℝ) * Real.log (Real.exp 1 * M / n) ≠ 0 := by positivity
  have e : n * Real.log (Real.exp 1 * M / n) / M *
      (M / (n * Real.log (Real.exp 1 * M / n))) = 1 := by
    field_simp
    exact div_self hnl0
  have hq : 0 ≤ n * Real.log (Real.exp 1 * M / n) / M := by positivity
  calc (1 : ℝ) = n * Real.log (Real.exp 1 * M / n) / M *
        (M / (n * Real.log (Real.exp 1 * M / n))) := e.symm
    _ ≤ n * Real.log (Real.exp 1 * M / n) / M * rseq M (k - 1) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hq

theorem ell_sum_le : ((n + 1 : ℕ) : ℝ) * ellP M (n + 1) ≤ LamP M n := by
  have hM := S.M_pos
  have hn := S.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.n1
  have hpos : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog0 : 0 ≤ Real.log (8 * ((n + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have h1 : Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ Real.log (16 * M) :=
    Real.log_le_log hpos (by push_cast; linarith [S.nM])
  have h2 := S.S7
  have hsM : 0 < √M := Real.sqrt_pos.mpr hM
  have h3 : 1 / √M ≤ lamC M n := by
    unfold lamC
    rw [show (1 : ℝ) / √M = √(1 / M) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right S.one_le_nlog hM.le
  have h4 : ((n + 1 : ℕ) : ℝ) * Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ n * √M := by
    have h5 : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
    have h6 : Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ √M / 2 := by linarith
    calc ((n + 1 : ℕ) : ℝ) * Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ (2 * n) * (√M / 2) :=
          mul_le_mul h5 h6 hlog0 (by positivity)
      _ = n * √M := by ring
  calc ((n + 1 : ℕ) : ℝ) * ellP M (n + 1)
      = ((n + 1 : ℕ) : ℝ) * Real.log (8 * ((n + 1 : ℕ) : ℝ)) / M := by unfold ellP; ring
    _ ≤ n * √M / M := div_le_div_of_nonneg_right h4 hM.le
    _ = n * (√M / M) := by ring
    _ = n * (1 / √M) := by rw [Real.sqrt_div_self']
    _ ≤ n * lamC M n := mul_le_mul_of_nonneg_left h3 hn.le
    _ = LamP M n := rfl

theorem om_sum_le : ∑ k ∈ Ico 2 (n + 1), omN M A k ≤ 2 * thetaP M := by
  have h := sum_Ico_le_two_mul_first (f := omN M A) (a := 2) (N := n + 1)
    (by have := S.n1; omega) (omN_nonneg M A) (fun i hi1 hi2 => by
      have hU := Useq_eq_rseq_mul S.M_pos (k := i) (by omega)
      have hr := S.r_ge (k := i) (by omega) (by omega)
      have hε := S.eps_pos
      have hUp := Useq_pos M (i - 1)
      unfold omN
      rw [Nat.add_sub_cancel]
      apply two_mul_one_div_sqrt_le (by positivity)
      rw [hU]
      nlinarith [mul_pos hε hUp])
  have h2 := S.om_le_θ (k := 2) le_rfl (by have := S.n1; omega)
  linarith

theorem z_sum_le : ∑ k ∈ Icc 1 n, zP M A (n + 1) k ≤ 3 * thetaP M + 2 * LamP M n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by have := S.n1; omega),
    zP_one]
  rw [Finset.sum_congr rfl (fun k hk => zP_eq M A (n + 1) (k := k)
    (by rw [mem_Ico] at hk; omega))]
  rw [sum_add_distrib, sum_add_distrib]
  have hρs : ∑ k ∈ Ico (1 + 1) (n + 1), rhoN M k ≤ n * lamC M n := by
    calc ∑ k ∈ Ico (1 + 1) (n + 1), rhoN M k ≤ ∑ k ∈ Ico (1 + 1) (n + 1), lamC M n :=
          sum_le_sum (fun k hk => by rw [mem_Ico] at hk; exact S.rho_le_c (by omega) (by omega))
      _ = ((n + 1 - (1 + 1) : ℕ) : ℝ) * lamC M n := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ n * lamC M n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) lamC_nonneg
  have hls : ∑ k ∈ Ico (1 + 1) (n + 1), ellP M (n + 1) ≤ n * ellP M (n + 1) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) S.ell_nonneg
  have hωs := S.om_sum_le
  have hl := S.ell_sum_le
  push_cast at hl
  rw [LamP_eq]
  rw [LamP_eq] at hl
  linarith

theorem z_last_le : zP M A (n + 1) (n + 1) ≤ thetaP M + 2 * LamP M n := by
  rw [S.z_last_eq]
  have hk : 2 ≤ n + 1 := by have := S.n1; omega
  have h1 := S.rho_le_c hk le_rfl
  have h2 := S.om_le_θ hk le_rfl
  have hl := S.ell_sum_le
  have hl0 := S.ell_nonneg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.n1
  have hc := lamC_nonneg (M := M) (n := n)
  push_cast at hl
  rw [LamP_eq] at hl ⊢
  nlinarith

theorem total_le : 2 * YP M A n + 3 * epsP M A + 20 * ∑ k ∈ Icc 1 n, zP M A (n + 1) k ≤
    65536 * XiP M A n := by
  have h1 := S.z_sum_le
  have h2 := S.z_last_le
  have h3 := S.eps_le_sum
  have h4 := S.invA_le_xi
  have hθ := S.θ_pos
  have hx := S.xio_nonneg
  have hL : 0 ≤ LamP M n := by rw [LamP_eq]; exact mul_nonneg S.n_pos.le lamC_nonneg
  unfold YP XiP
  linarith

theorem prod_le_exp : ∏ k ∈ Icc 1 n, (1 + 20 * zP M A (n + 1) k) ≤
    Real.exp (20 * ∑ k ∈ Icc 1 n, zP M A (n + 1) k) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun k _ => by linarith [S.z_nonneg k])
  intro k _
  have := Real.add_one_le_exp (20 * zP M A (n + 1) k)
  linarith

theorem X1_ge {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (hRM : Real.log R = M)
    (hA : Real.log (α * R) = A) :
    α * (Real.log (α * R) / Real.log R) * R / Useq (Real.log R) n *
        Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) ≤ X1 R α n := by
  subst hRM hA
  have hY := S.Y_le
  have hY0 := S.Y_nonneg
  have hε := S.eps_pos
  have hU := Useq_pos (Real.log R) n
  have hPi : 0 < ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k) :=
    prod_pos (fun k _ => by linarith [S.z_nonneg k])
  have hK : 0 ≤ α * (Real.log (α * R) / Real.log R) * R := by
    have := S.A_pos; have := S.M_pos; positivity
  have hkey : Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) *
      ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) *
        ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k)) ≤
      1 - YP (Real.log R) (Real.log (α * R)) n := by
    have e1 : 1 + 3 * epsP (Real.log R) (Real.log (α * R)) ≤
        Real.exp (3 * epsP (Real.log R) (Real.log (α * R))) := by
      linarith [Real.add_one_le_exp (3 * epsP (Real.log R) (Real.log (α * R)))]
    have e2 := S.prod_le_exp
    have e3 : Real.exp (-(2 * YP (Real.log R) (Real.log (α * R)) n)) ≤
        1 - YP (Real.log R) (Real.log (α * R)) n := by
      have := neg_two_mul_le_log_one_sub hY0 hY
      calc Real.exp (-(2 * YP (Real.log R) (Real.log (α * R)) n))
          ≤ Real.exp (Real.log (1 - YP (Real.log R) (Real.log (α * R)) n)) :=
            Real.exp_le_exp.mpr this
        _ = _ := Real.exp_log (by linarith)
    have htot := S.total_le
    calc Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) *
          ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) *
            ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k))
        ≤ Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) *
          (Real.exp (3 * epsP (Real.log R) (Real.log (α * R))) *
            Real.exp (20 * ∑ k ∈ Icc 1 n, zP (Real.log R) (Real.log (α * R)) (n + 1) k)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul e1 e2 hPi.le (Real.exp_pos _).le
      _ = Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n) +
            3 * epsP (Real.log R) (Real.log (α * R)) +
            20 * ∑ k ∈ Icc 1 n, zP (Real.log R) (Real.log (α * R)) (n + 1) k) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (-(2 * YP (Real.log R) (Real.log (α * R)) n)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := e3
  unfold X1
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hU (by positivity)]
  calc α * (Real.log (α * R) / Real.log R) * R *
        Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) *
        ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * Useq (Real.log R) n *
          ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k))
      = (α * (Real.log (α * R) / Real.log R) * R * Useq (Real.log R) n) *
          (Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) *
            ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) *
              ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k))) := by
        ring
    _ ≤ (α * (Real.log (α * R) / Real.log R) * R * Useq (Real.log R) n) *
          (1 - YP (Real.log R) (Real.log (α * R)) n) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hK hU.le)
    _ = _ := by ring

end Small

/-! ## The smallness facts from `A ≥ 2^130`, `n ≤ 2^-44 M` -/

theorem sqrt_ge_of {x : ℝ} (h : 2 ^ 130 ≤ x) : 2 ^ 65 ≤ √x := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

theorem xio_of {A : ℝ} (h : 2 ^ 130 ≤ A) : Real.log (Real.exp 1 * A) / A ≤ 1 / 2 ^ 20 := by
  have hA : 0 < A := by linarith
  have hs := sqrt_ge_of h
  have hsq : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hlog := log_le_two_sqrt hA
  rw [div_le_iff₀ hA, Real.log_mul (Real.exp_pos 1).ne' hA.ne', Real.log_exp]
  nlinarith

theorem exp_one_le_of {M : ℝ} (h : 16 ≤ M) : Real.exp 1 ≤ M := by
  have := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)
  linarith [exp_two_le]

theorem two_le_log_of {M : ℝ} (h : 16 ≤ M) : 2 ≤ Real.log M := by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_two_le]

theorem r1_ge_of {M : ℝ} (h : 2 ^ 130 ≤ M) : 2 ^ 60 ≤ rseq M 1 := by
  have hM : 0 < M := by linarith
  have h1 := div_log_le_rseq_one (exp_one_le_of (by linarith : (16 : ℝ) ≤ M))
  have hl : 0 < Real.log M := by linarith [two_le_log_of (by linarith : (16 : ℝ) ≤ M)]
  have hs := sqrt_ge_of h
  have hsq : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hlog := log_le_two_sqrt hM
  refine le_trans ?_ h1
  rw [le_div_iff₀ hl]
  nlinarith

theorem theta_small_of {M : ℝ} (h : 2 ^ 130 ≤ M) : thetaP M ≤ 1 / 2 ^ 20 := by
  have hM : 0 < M := by linarith
  have hr := r1_ge_of h
  have hc := thetaP_cube hM
  have hθ := thetaP_pos hM
  by_contra hcon
  have hlt : (1 / 2 ^ 20 : ℝ) ^ 3 < thetaP M ^ 3 :=
    pow_lt_pow_left₀ (lt_of_not_ge hcon) (by norm_num) (by norm_num)
  have h2 : (1 / 2 ^ 20 : ℝ) ^ 3 * rseq M 1 < thetaP M ^ 3 * rseq M 1 :=
    mul_lt_mul_of_pos_right hlt (by linarith)
  rw [hc] at h2
  norm_num at h2
  linarith

theorem nlog_small {M : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : 2 ^ 44 * (n : ℝ) ≤ M) :
    (n : ℝ) * Real.log (Real.exp 1 * M / n) ≤ M / 2 ^ 20 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := by nlinarith
  have hy : 2 ^ 44 ≤ M / n := by rw [le_div_iff₀ hn0]; linarith
  have hy0 : 0 < M / n := by linarith
  have ht : 2 ^ 22 ≤ √(M / n) := by
    rw [Real.le_sqrt (by norm_num) hy0.le]; linarith
  have hsq : √(M / n) ^ 2 = M / n := Real.sq_sqrt hy0.le
  have hlog := log_le_two_sqrt hy0
  have e : Real.log (Real.exp 1 * M / n) = 1 + Real.log (M / n) := by
    rw [log_exp_one_mul_div hM hn0, Real.log_div hM.ne' hn0.ne']; ring
  have key : 1 + Real.log (M / n) ≤ M / n / 2 ^ 20 := by nlinarith
  rw [e]
  calc (n : ℝ) * (1 + Real.log (M / n)) ≤ n * (M / n / 2 ^ 20) :=
        mul_le_mul_of_nonneg_left key hn0.le
    _ = M / 2 ^ 20 := by field_simp

theorem S7_of {M : ℝ} (h : 2 ^ 130 ≤ M) : 2 * Real.log (16 * M) ≤ √M := by
  have hM : 0 < M := by linarith
  have hs := sqrt_ge_of h
  have hs0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hu : 2 ^ 32 ≤ √(√M) := by
    rw [Real.le_sqrt (by norm_num) hs0]; linarith
  have hu0 : 0 < √(√M) := by linarith
  have hsu : √(√M) ^ 2 = √M := Real.sq_sqrt hs0
  have hMs : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hM4 : M = √(√M) ^ 4 := by
    calc M = √M ^ 2 := hMs.symm
      _ = (√(√M) ^ 2) ^ 2 := by rw [hsu]
      _ = √(√M) ^ 4 := by ring
  have hlogM : Real.log M = 4 * Real.log (√(√M)) := by
    conv_lhs => rw [hM4]
    rw [Real.log_pow]; norm_num
  have hlu := Real.log_le_sub_one_of_pos hu0
  have hl16 : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num); linarith
  rw [Real.log_mul (by norm_num) hM.ne', hlogM]
  nlinarith

theorem S5_of {M : ℝ} (h : 2 ^ 130 ≤ M) : Real.log (rseq M 1) / 3 ≤ thetaP M * M := by
  have hM : 0 < M := by linarith
  have hr := r1_ge_of h
  have hr0 : 0 < rseq M 1 := by linarith
  have hθ := thetaP_pos hM
  have hc := thetaP_cube hM
  have hlM := two_le_log_of (by linarith : (16 : ℝ) ≤ M)
  have hrM : rseq M 1 ≤ M := by
    have h1 := rseq_one_le (by linarith : (1 : ℝ) < M)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hL0 : 0 ≤ Real.log (rseq M 1) / 3 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ rseq M 1 by linarith); linarith
  have hs := sqrt_ge_of h
  have hsq : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hlog := log_le_two_sqrt hM
  have hLs : Real.log (rseq M 1) / 3 ≤ 2 * √M / 3 := by
    have := Real.log_le_log hr0 hrM; linarith
  have h1 : (Real.log (rseq M 1) / 3) ^ 3 ≤ (2 * √M / 3) ^ 3 := pow_le_pow_left₀ hL0 hLs 3
  have h2 : (2 * √M / 3) ^ 3 ≤ M ^ 2 := by
    have hs0 := Real.sqrt_nonneg M
    have : (2 * √M / 3) ^ 3 ≤ (√M ^ 2) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ √M by linarith) (pow_nonneg hs0 3)]
    rwa [hsq] at this
  have hθM : 1 ≤ thetaP M ^ 3 * M := by
    calc (1 : ℝ) = thetaP M ^ 3 * rseq M 1 := hc.symm
      _ ≤ thetaP M ^ 3 * M := mul_le_mul_of_nonneg_left hrM (by positivity)
  have h3 : M ^ 2 ≤ (thetaP M * M) ^ 3 := by
    have : (thetaP M * M) ^ 3 = (thetaP M ^ 3 * M) * M ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg M]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h1.trans (h2.trans h3))

theorem small_of_large {R α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hα : 0 < α)
    (hα1 : α ≤ 1) (hA : (2 : ℝ) ^ 130 ≤ Real.log (α * R))
    (hnM : (n : ℝ) ≤ 1 / 2 ^ 44 * Real.log R) : Small (Real.log R) (Real.log (α * R)) n := by
  have hR0 : 0 < R := by linarith
  have hAM : Real.log (α * R) ≤ Real.log R := by
    rw [Real.log_mul hα.ne' hR0.ne']
    linarith [Real.log_nonpos hα.le hα1]
  have hM : (2 : ℝ) ^ 130 ≤ Real.log R := hA.trans hAM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h44 : 2 ^ 44 * (n : ℝ) ≤ Real.log R := by
    have := mul_le_mul_of_nonneg_left hnM (by norm_num : (0 : ℝ) ≤ 2 ^ 44)
    rw [← mul_assoc, show (2 : ℝ) ^ 44 * (1 / 2 ^ 44) = 1 by norm_num, one_mul] at this
    exact this
  obtain ⟨hnM', hnlog⟩ := range_of_eight_mul_le (M := Real.log R) hn (by linarith)
  have hS7 := S7_of hM
  have hMpos : 0 < Real.log R := by linarith
  refine
    { n1 := hn
      AM := hAM
      A_big := by linarith
      M_pos := hMpos
      xio := xio_of hA
      θ_small := theta_small_of hM
      nM := hnM'
      nlog := hnlog
      rn := ?_
      ell := ?_
      S5 := S5_of hM
      S7 := hS7
      log5 := ?_ }
  · have h1 := rseq_ge (M := Real.log R) hn hnM'
    have h2 := nlog_small hn h44
    have hpos : 0 < (n : ℝ) * Real.log (Real.exp 1 * Real.log R / n) := by
      have := one_le_log_of_exp_one_le
        (M := Real.exp 1 * Real.log R / n) (by
          rw [le_div_iff₀ (by linarith)]
          have := Real.exp_pos 1
          nlinarith)
      nlinarith
    refine le_trans ?_ h1
    calc (2 : ℝ) ^ 20 = Real.log R / (Real.log R / 2 ^ 20) := by field_simp
      _ ≤ Real.log R / ((n : ℝ) * Real.log (Real.exp 1 * Real.log R / n)) :=
          div_le_div_of_nonneg_left hMpos.le hpos h2
  · unfold ellP
    have hs := sqrt_ge_of hM
    have hsq : √(Real.log R) ^ 2 = Real.log R := Real.sq_sqrt hMpos.le
    have h1 : Real.log (8 * ((n + 1 : ℕ) : ℝ)) ≤ Real.log (16 * Real.log R) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    rw [div_le_iff₀ hMpos]
    nlinarith
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith

/-! ## Assembly -/

theorem td_le_of_lt_X1 {R α T : ℝ} {n : ℕ} (S : Small (Real.log R) (Real.log (α * R)) n)
    (hR : 0 < R) (hTX : T < X1 R α n) :
    tP (Real.log R) (Real.log (α * R))
        ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1) (n + 1) ≤
      α * (Real.log (α * R) / Real.log R) * (1 - YP (Real.log R) (Real.log (α * R)) n) := by
  have hε := S.eps_pos
  have hU := Useq_pos (Real.log R) n
  have hPi : 0 < ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k) :=
    prod_pos (fun k _ => by linarith [S.z_nonneg k])
  unfold X1 at hTX
  rw [lt_div_iff₀ (by positivity)] at hTX
  rw [S.tP_last]
  rw [show (1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R * Useq (Real.log R) n *
      ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k) =
      T * ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * Useq (Real.log R) n *
        ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k)) / R by ring]
  rw [div_le_iff₀ hR]
  linarith

theorem params_of_small {R α T : ℝ} {n : ℕ} (S : Small (Real.log R) (Real.log (α * R)) n)
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T) (hTX : T < X1 R α n) :
    RefinedParams R α (epsP (Real.log R) (Real.log (α * R))) T (n + 1)
      (tP (Real.log R) (Real.log (α * R))
        ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1))
      (mP (Real.log R) (Real.log (α * R))
        ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1))
      (thetaP (Real.log R) ^ 2) := by
  have hε := S.eps_pos
  have ha : 0 < (1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R := by positivity
  have htd := td_le_of_lt_X1 S hR hTX
  have hθ := S.θ_pos
  have hθ1 := S.θ_le_one
  have hcube : (1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R ≤
      thetaP (Real.log R) ^ 3 := by
    have h1 := S.a_le_cube ha
    have h2 := S.td_le_alpha hα htd
    have h3 : thetaP (Real.log R) ^ 3 * tP (Real.log R) (Real.log (α * R))
        ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1) (n + 1) ≤
        thetaP (Real.log R) ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left (h2.trans hα1) (by positivity)
    linarith
  have hθ3 : thetaP (Real.log R) ^ 3 ≤ thetaP (Real.log R) :=
    pow_le_of_le_one hθ.le hθ1 (by norm_num)
  exact
    { ε_pos := hε
      ε_le_one := S.eps_le_one
      T_pos := hT
      a_lt_one := by linarith [S.θ_small]
      h_pos := pow_pos hθ 2
      h_le_one := pow_le_one₀ hθ.le hθ1
      t_one := tP_one _ _ _ _
      t_pos := fun k _ hk => S.tP_pos ha hk
      t_mono := fun k hk1 hk => S.tP_le_succ ha hk1 (by omega)
      m_pos := fun k hk1 _ => by
        rcases Nat.eq_or_lt_of_le hk1 with h | h
        · subst h
          rw [mP_one_eq]
          apply Nat.one_le_ceil_iff.mpr
          have := Real.log_pos (show (1 : ℝ) < rseq (Real.log R) 1 by linarith [S.r1_ge])
          positivity
        · rw [mP_eq _ _ _ _ h]
          apply Nat.one_le_ceil_iff.mpr
          have := S.tP_pos ha (k := k) (by omega)
          apply Real.sqrt_pos.mpr
          positivity
      first_gap := S.first_gap ha hcube
      first_exp := S.first_exp hR rfl ha hcube
      stage_gap := fun k hk2 hk => S.stage_gap ha hk2 (by omega)
      stage_exp := fun k hk2 hk => S.stage_exp hR rfl ha hcube hk2 (by omega)
      out_gap := S.out_gap hR hα rfl ha htd
      out_exp := S.out_exp hR rfl hα rfl ha hcube htd }

theorem theorem4_numerics : ∃ A₀ η₀ : ℝ, 0 < η₀ ∧ ∀ (R α : ℝ) (n : ℕ), 1 ≤ n → 1 ≤ R → 0 < α →
    α ≤ 1 → A₀ ≤ Real.log (α * R) → (n : ℝ) ≤ η₀ * Real.log R →
    (∀ T, 0 < T → T < X1 R α n →
      RefinedParams R α (epsP (Real.log R) (Real.log (α * R))) T (n + 1)
        (tP (Real.log R) (Real.log (α * R))
          ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1))
        (mP (Real.log R) (Real.log (α * R))
          ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * T / R) (n + 1))
        (thetaP (Real.log R) ^ 2)) ∧
    α * (Real.log (α * R) / Real.log R) * R / Useq (Real.log R) n *
        Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n)) ≤ X1 R α n := by
  refine ⟨2 ^ 130, 1 / 2 ^ 44, by norm_num, ?_⟩
  intro R α n hn hR hα hα1 hA hnM
  have hR0 : 0 < R := by linarith
  have S := small_of_large hn hR hα hα1 hA hnM
  exact ⟨fun T hT hTX => params_of_small S hR0 hα hα1 hT hTX, S.X1_ge hR0 hα rfl rfl⟩

end AdaptiveSearch
