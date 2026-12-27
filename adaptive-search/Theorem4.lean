module

public import RefinedFinite
public import RefinedNumerics
public import SearchBound

@[expose] public section

/-! # Theorem 4 (refined recurrence on the slice): the statements

* `theorem4`: the explicit form.  There are absolute constants `A₀, η₀ > 0` such that, with
  `R = W - K + 1`, `M = ln R`, `A = ln(αR)`, `β = A/M`, `n = d - 1`, whenever `A ≥ A₀` and
  `1 ≤ n ≤ η₀ M`,
  `T ≥ αβR/U_n · exp(-65536 (θ + ln(eA)/A + n √(n ln(eM/n)/M)))`, `θ = r_1^{-1/3}`.
  This is the paper's uniform statement with the `O(·)` constant made explicit.
* `theorem4_fixed_depth`: for fixed `d ≥ 2` and `α`, `T ≥ (1 - C_d (J/M)^{1/3}) αR/U_n`
  for `R` large, `J = ln M`.
* `theorem4_sharp`: for fixed `d ≥ 2`, `α`, and every `ε > 0`, for `R` large,
  `T ≥ (α - ε) (d-1)! R (ln ln R / ln R)^{d-1}`.
-/

namespace AdaptiveSearch

open Finset

/-- The lower bound of Theorem 4:
`αβR/U_n · exp(-65536 Ξ)` with `M = ln R`, `A = ln(αR)`, `β = A/M`, `Ξ = XiP M A n`. -/
noncomputable def thm4Bound (α R : ℝ) (n : ℕ) : ℝ :=
  α * (Real.log (α * R) / Real.log R) * R / Useq (Real.log R) n *
    Real.exp (-(65536 * XiP (Real.log R) (Real.log (α * R)) n))

/-- A cost bound on the slice is nonnegative. -/
theorem cost_nonneg {W K d : ℕ} (hKW : K < W) {σ : Type*} [Fintype σ]
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ}
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ T) : 0 ≤ T := by
  obtain ⟨p, hp⟩ := SearchBalance.hypersimplex_nonempty hKW
  have hpb : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j => ⟨hp.1.1 j, hp.1.2 j⟩
  have hpos := pbin_univ_pos hKW.le hpb hp.2
  have h := sliceLaw_sum_le hpb hpos (fun x => 𝒜.expCost x) hcost
  have h0 : 0 ≤ ∑ x, sliceLaw p K x * 𝒜.expCost x := sum_nonneg fun x _ =>
    mul_nonneg (sliceLaw_nonneg hpb x)
      (sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s) (Nat.cast_nonneg _))
  linarith

/-- **Theorem 4** (explicit form).  The paper's `O(·)` in the exponent is `65536`; "`A → ∞`"
and "`n = o(M)`" become `A₀ ≤ A` and `n ≤ η₀ M` for absolute constants `A₀`, `η₀ > 0`.
The only cited result is Brouwer's fixed-point theorem (`hfp`). -/
theorem theorem4 : ∃ A₀ η₀ : ℝ, 0 < η₀ ∧ ∀ {W K d : ℕ}, SearchBalance.Brouwer W → 1 ≤ K →
    K < W → 2 ≤ d → ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
    {α T : ℝ}, 0 < α → α ≤ 1 →
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    A₀ ≤ Real.log (α * ((W : ℝ) - K + 1)) →
    ((d - 1 : ℕ) : ℝ) ≤ η₀ * Real.log ((W : ℝ) - K + 1) →
    thm4Bound α ((W : ℝ) - K + 1) (d - 1) ≤ T := by
  obtain ⟨A₀, η₀, hη₀, hnum⟩ := theorem4_numerics
  refine ⟨A₀, η₀, hη₀, ?_⟩
  intro W K d hfp hK1 hKW hd σ _ 𝒜 α T hα hα1 hvalid hcost hA hn
  have hR1 : 1 ≤ (W : ℝ) - K + 1 := by
    have h : (K : ℝ) + 1 ≤ W := by exact_mod_cast hKW
    linarith
  obtain ⟨hpar, hX⟩ := hnum _ α (d - 1) (by omega) hR1 hα hα1 hA hn
  have hT0 := cost_nonneg hKW 𝒜 hcost
  by_contra hlt
  push Not at hlt
  have hB : 0 < thm4Bound α ((W : ℝ) - K + 1) (d - 1) := hT0.trans_lt hlt
  have hX0 : 0 < X1 ((W : ℝ) - K + 1) α (d - 1) := hB.trans_le hX
  have hTX : T < X1 ((W : ℝ) - K + 1) α (d - 1) := hlt.trans_le hX
  set T' := max T (X1 ((W : ℝ) - K + 1) α (d - 1) / 2) with hT'
  have hT'pos : 0 < T' := lt_max_of_lt_right (by positivity)
  have hT'X : T' < X1 ((W : ℝ) - K + 1) α (d - 1) := max_lt hTX (by linarith)
  have hP := hpar T' hT'pos hT'X
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hP
  exact refined_finite hfp hK1 hKW hd 𝒜 hvalid
    (fun x hx => (hcost x hx).trans (le_max_left _ _)) hP

/-! ## The fixed-depth form -/

/-- For fixed `n ≥ 1` and `α`, the factor `β exp(-65536 Ξ)` is at least `1 - C (J/M)^{1/3}`
for large `M` (`A = M + ln α`, `J = ln M`). -/
theorem thm4_factor {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C M₁ : ℝ, 0 < M₁ ∧ ∀ M, M₁ ≤ M →
      1 - C * (Real.log M / M) ^ (1 / 3 : ℝ) ≤
        ((M + Real.log α) / M) * Real.exp (-(65536 * XiP M (M + Real.log α) n)) := by
  set c := -Real.log α with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith [Real.log_nonpos hα.le hα1]
  set D : ℝ := 5 + n * Real.sqrt (2 * n) with hD
  refine ⟨c + 65536 * D, max (Real.exp 1) (2 * c), lt_max_of_lt_left (Real.exp_pos 1), ?_⟩
  intro M hM
  have hMe : Real.exp 1 ≤ M := (le_max_left _ _).trans hM
  have hMc : 2 * c ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hMe
  set J := Real.log M with hJ
  have hJ1 : 1 ≤ J := one_le_log_of_exp_one_le hMe
  have hJM : J ≤ M := by have := Real.log_le_sub_one_of_pos hM0; linarith
  set z := J / M with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hM0]; exact hJM
  set y := z ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hz0.le _
  have hzy : z ≤ y := by
    have := Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hsz : Real.sqrt z ≤ y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num)
  -- θ ≤ y
  have hθ : thetaP M ≤ y := by
    have hr := div_log_le_rseq_one hMe
    have hMJ : 0 < M / J := by positivity
    unfold thetaP
    rw [Real.rpow_neg (hMJ.trans_le hr).le, hy, hz, Real.div_rpow (by linarith) hM0.le]
    rw [show J ^ (1 / 3 : ℝ) / M ^ (1 / 3 : ℝ) = ((M / J) ^ (1 / 3 : ℝ))⁻¹ by
      rw [Real.div_rpow hM0.le (by linarith), inv_div]]
    exact inv_anti₀ (Real.rpow_pos_of_pos hMJ _) (Real.rpow_le_rpow hMJ.le hr (by norm_num))
  have hθ0 : 0 ≤ thetaP M := Real.rpow_nonneg (rseq_pos hM0 le_rfl).le _
  -- A
  set A := M + Real.log α with hA
  have hA2 : M / 2 ≤ A := by rw [hA]; linarith
  have hAM : A ≤ M := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hA1 : 1 < A := by
    have : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h2 : (1 : ℝ) + 1 < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      linarith
    linarith
  have hlogeA : Real.log (Real.exp 1 * A) = 1 + Real.log A := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hA0.ne', Real.log_exp]
  have hlogA : Real.log A ≤ J := Real.log_le_log hA0 hAM
  have hlogA0 : 0 < Real.log A := Real.log_pos hA1
  have hterm2 : Real.log (Real.exp 1 * A) / A ≤ 4 * y := by
    rw [div_le_iff₀ hA0, hlogeA]
    have e : 4 * z * A = 2 * J + 4 * z * (A - M / 2) := by rw [hz]; field_simp; ring
    have h1 : 0 ≤ 4 * z * (A - M / 2) := by
      have := sub_nonneg.2 hA2
      positivity
    have h2 : 4 * z * A ≤ 4 * y * A := by
      have := mul_le_mul_of_nonneg_right hzy hA0.le
      linarith
    linarith
  have hterm2' : 0 ≤ Real.log (Real.exp 1 * A) / A := by
    rw [hlogeA]; positivity
  -- Λ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hterm3 : LamP M n ≤ n * Real.sqrt (2 * n) * y := by
    unfold LamP
    have hlog : Real.log (Real.exp 1 * M / n) ≤ 2 * J := by
      have h1 : Real.exp 1 * M / n ≤ Real.exp 1 * M := div_le_self (by positivity) hn1
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp] at h2
      linarith
    have hin : (n : ℝ) * Real.log (Real.exp 1 * M / n) / M ≤ 2 * n * z := by
      rw [hz, div_le_iff₀ hM0]
      have := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ n)
      field_simp
      linarith
    have hs : Real.sqrt ((n : ℝ) * Real.log (Real.exp 1 * M / n) / M) ≤
        Real.sqrt (2 * n) * y := by
      refine (Real.sqrt_le_sqrt hin).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left hsz (Real.sqrt_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by linarith)
  have hterm3' : 0 ≤ LamP M n := by unfold LamP; positivity
  have hXi : XiP M A n ≤ D * y := by
    unfold XiP
    rw [hD]
    nlinarith
  have hXi0 : 0 ≤ XiP M A n := by unfold XiP; linarith
  -- β
  have hβ : (M + Real.log α) / M = 1 - c / M := by rw [hc]; field_simp; ring
  have hx0 : 0 ≤ c / M := div_nonneg hc0 hM0.le
  have hx1 : c / M ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
  have hxy : c / M ≤ c * y := by
    have h1 : c / M ≤ c * z := by
      rw [hz, div_le_iff₀ hM0]
      have : c * (J / M) * M = c * J := by field_simp
      rw [this]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hzy hc0)
  have hexp : 1 - 65536 * XiP M A n ≤ Real.exp (-(65536 * XiP M A n)) := by
    have := Real.add_one_le_exp (-(65536 * XiP M A n))
    linarith
  have hexp0 := Real.exp_pos (-(65536 * XiP M A n))
  rw [hβ]
  calc 1 - (c + 65536 * D) * y ≤ 1 - c / M - 65536 * XiP M A n := by nlinarith
    _ ≤ (1 - c / M) * (1 - 65536 * XiP M A n) := by nlinarith
    _ ≤ (1 - c / M) * Real.exp (-(65536 * XiP M A n)) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)

/-- **Theorem 4, fixed depth.**  For fixed `d ≥ 2` and `α ∈ (0, 1]` there are `C` and `R₀`
with `T ≥ (1 - C (J/M)^{1/3}) αR/U_n` whenever `R = W - K + 1 ≥ R₀` (`M = ln R`,
`J = ln M`, `n = d - 1`). -/
theorem theorem4_fixed_depth {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C R₀ : ℝ, ∀ {W K : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 →
    (1 - C * (Real.log (Real.log ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) ^
        (1 / 3 : ℝ)) * α * ((W : ℝ) - K + 1) / Useq (Real.log ((W : ℝ) - K + 1)) (d - 1) ≤ T := by
  obtain ⟨A₀, η₀, hη₀, h4⟩ := theorem4
  obtain ⟨C, M₁, hM₁, hfac⟩ := thm4_factor (n := d - 1) (by omega) hα hα1
  refine ⟨C, max (Real.exp M₁) (max (Real.exp (A₀ - Real.log α))
    (Real.exp (((d - 1 : ℕ) : ℝ) / η₀))), ?_⟩
  intro W K hfp hK1 hKW σ _ 𝒜 T hvalid hcost hR
  set R := (W : ℝ) - K + 1 with hRdef
  have hR0 : 0 < R := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hR)
  have hM1 : M₁ ≤ Real.log R :=
    (Real.le_log_iff_exp_le hR0).2 ((le_max_left _ _).trans hR)
  have hlogαR : Real.log (α * R) = Real.log R + Real.log α := by
    rw [Real.log_mul hα.ne' hR0.ne', add_comm]
  have hA : A₀ ≤ Real.log (α * R) := by
    have := (Real.le_log_iff_exp_le hR0).2
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    rw [hlogαR]; linarith
  have hn : ((d - 1 : ℕ) : ℝ) ≤ η₀ * Real.log R := by
    have := (Real.le_log_iff_exp_le hR0).2
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
    rw [div_le_iff₀ hη₀] at this
    linarith
  have hB := h4 hfp hK1 hKW hd 𝒜 hα hα1 hvalid hcost hA hn
  have hF := hfac (Real.log R) hM1
  have hM0 : 0 < Real.log R := hM₁.trans_le hM1
  have hU := Useq_pos (Real.log R) (d - 1)
  refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hF
    (by positivity : (0 : ℝ) ≤ α * R / Useq (Real.log R) (d - 1)))) (le_of_eq_of_le ?_ hB)
  · ring
  · unfold thm4Bound
    rw [hlogαR]
    ring

/-- **Theorem 4, sharp fixed-depth corollary.**  For fixed `d ≥ 2`, `α ∈ (0,1]`, and every
`ε > 0`, for `R = W - K + 1` large enough, `T ≥ (α - ε) (d-1)! R (ln ln R / ln R)^{d-1}`. -/
theorem theorem4_sharp {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {W K : ℕ}, SearchBalance.Brouwer W → 1 ≤ K → K < W →
    ∀ {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {T : ℝ},
    (∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) →
    (∀ x, wt x = K → 𝒜.expCost x ≤ T) →
    R₀ ≤ (W : ℝ) - K + 1 →
    (α - ε) * ((d - 1).factorial : ℝ) * ((W : ℝ) - K + 1) *
      (Real.log (Real.log ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) ^ (d - 1) ≤ T := by
  rcases le_or_gt α ε with hαε | hαε
  · -- the left side is not positive
    refine ⟨Real.exp (Real.exp 1), ?_⟩
    intro W K hfp hK1 hKW σ _ 𝒜 T hvalid hcost hR
    have hT0 := cost_nonneg hKW 𝒜 hcost
    have hR0 : 0 < (W : ℝ) - K + 1 := (Real.exp_pos _).trans_le hR
    have hM : Real.exp 1 ≤ Real.log ((W : ℝ) - K + 1) := (Real.le_log_iff_exp_le hR0).2 hR
    have hM0 : 0 < Real.log ((W : ℝ) - K + 1) := (Real.exp_pos 1).trans_le hM
    have hJ0 : 0 ≤ Real.log (Real.log ((W : ℝ) - K + 1)) :=
      (zero_le_one.trans (one_le_log_of_exp_one_le hM))
    have h1 : (α - ε) * ((d - 1).factorial : ℝ) * ((W : ℝ) - K + 1) *
        (Real.log (Real.log ((W : ℝ) - K + 1)) / Real.log ((W : ℝ) - K + 1)) ^ (d - 1) ≤ 0 := by
      have hf : (0 : ℝ) ≤ ((d - 1).factorial : ℝ) := Nat.cast_nonneg _
      have hp : 0 ≤ (Real.log (Real.log ((W : ℝ) - K + 1)) /
          Real.log ((W : ℝ) - K + 1)) ^ (d - 1) := by positivity
      have := mul_nonneg (mul_nonneg hf hR0.le) hp
      nlinarith
    linarith
  -- ε' with α (1 - ε')² ≥ α - ε
  set ε' := ε / (2 * α) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 / 2 := by rw [hε', div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨C, R₁, hfix⟩ := theorem4_fixed_depth hd hα hα1
  obtain ⟨M₀, hU⟩ := one_div_Useq_ge_eps (d - 1) ε' hε'0
  set C' := max C 1 with hC'
  have hC'0 : 0 < C' := lt_max_of_lt_right one_pos
  -- `J/M ≤ δ` with `δ^{1/3} C' ≤ ε'`
  set δ := (ε' / C') ^ 3 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨max R₁ (Real.exp (max (max M₀ (Real.exp 1)) (16 / δ ^ 2))), ?_⟩
  intro W K hfp hK1 hKW σ _ 𝒜 T hvalid hcost hR
  set R := (W : ℝ) - K + 1 with hRdef
  have hR0 : 0 < R := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hR)
  have hMbig : max (max M₀ (Real.exp 1)) (16 / δ ^ 2) ≤ Real.log R :=
    (Real.le_log_iff_exp_le hR0).2 ((le_max_right _ _).trans hR)
  set M := Real.log R with hMdef
  have hMe : Real.exp 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMbig)
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hMe
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMbig)
  have hMδ : 16 / δ ^ 2 ≤ M := (le_max_right _ _).trans hMbig
  set J := Real.log M with hJdef
  have hJ1 : 1 ≤ J := one_le_log_of_exp_one_le hMe
  -- J/M ≤ δ via J ≤ 2√M
  have hzδ : J / M ≤ δ := by
    have h1 := log_le_two_sqrt hM0
    have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
    have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
    have h4 : 4 / δ ≤ Real.sqrt M := by
      rw [show (4 : ℝ) / δ = Real.sqrt ((4 / δ) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; linarith [hMδ])
    rw [div_le_iff₀ hM0]
    calc J ≤ 2 * Real.sqrt M := h1
      _ ≤ δ * M := by
        have h5 : 4 ≤ δ * Real.sqrt M := by rwa [div_le_iff₀ hδ0, mul_comm] at h4
        have e : δ * M = (δ * Real.sqrt M) * Real.sqrt M := by
          rw [mul_assoc, ← sq, hsq]
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_right h5 hsM.le]
  have hz0 : 0 ≤ J / M := by positivity
  have hy : C * (J / M) ^ (1 / 3 : ℝ) ≤ ε' := by
    have h1 : (J / M) ^ (1 / 3 : ℝ) ≤ δ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hz0 hzδ (by norm_num)
    have h2 : δ ^ (1 / 3 : ℝ) = ε' / C' := by
      rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : 0 ≤ (J / M) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hz0 _
    have h4 : C ≤ C' := le_max_left _ _
    calc C * (J / M) ^ (1 / 3 : ℝ) ≤ C' * (J / M) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h4 h3
      _ ≤ C' * (ε' / C') := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC'0.le
      _ = ε' := by field_simp
  have hT := hfix hfp hK1 hKW 𝒜 hvalid hcost ((le_max_left _ _).trans hR)
  have hUb := hU M hMM₀
  have hUpos := Useq_pos M (d - 1)
  have hp : 0 ≤ (J / M) ^ (d - 1) := by positivity
  have hfac : (0 : ℝ) ≤ ((d - 1).factorial : ℝ) := Nat.cast_nonneg _
  -- assemble
  have key : (α - ε) * ((d - 1).factorial : ℝ) * R * (J / M) ^ (d - 1) ≤
      (1 - C * (J / M) ^ (1 / 3 : ℝ)) * α * R / Useq M (d - 1) := by
    have h1 : (1 - ε') ≤ 1 - C * (J / M) ^ (1 / 3 : ℝ) := by linarith
    have h2 : (1 - ε') * ((d - 1).factorial : ℝ) * (J / M) ^ (d - 1) ≤ 1 / Useq M (d - 1) := hUb
    have h3 : α - ε ≤ α * (1 - ε') * (1 - ε') := by
      have : α * ε' = ε / 2 := by rw [hε']; field_simp
      nlinarith [sq_nonneg ε']
    have hX : 0 ≤ ((d - 1).factorial : ℝ) * R * (J / M) ^ (d - 1) := by positivity
    calc (α - ε) * ((d - 1).factorial : ℝ) * R * (J / M) ^ (d - 1)
        = (α - ε) * (((d - 1).factorial : ℝ) * R * (J / M) ^ (d - 1)) := by ring
      _ ≤ (α * (1 - ε') * (1 - ε')) * (((d - 1).factorial : ℝ) * R * (J / M) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right h3 hX
      _ = (1 - ε') * α * R * ((1 - ε') * ((d - 1).factorial : ℝ) * (J / M) ^ (d - 1)) := by ring
      _ ≤ (1 - ε') * α * R * (1 / Useq M (d - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
      _ ≤ (1 - C * (J / M) ^ (1 / 3 : ℝ)) * α * R * (1 / Useq M (d - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hR0.le
          exact mul_le_mul_of_nonneg_right h1 hα.le
      _ = (1 - C * (J / M) ^ (1 / 3 : ℝ)) * α * R / Useq M (d - 1) := by ring
  exact key.trans hT

end AdaptiveSearch
