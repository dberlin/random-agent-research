module

public import Basic
public import WeightedCross
public import Ratios
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Definitions for Theorem 4 (paper, "A refined recurrence on the slice")

* the stage constants of the finite argument: the profile coefficient `Cstage` of Theorem 2
  with `δ_ℓ = √(t_ℓ t_k)` and the transcript correction `Bstage` for stages `k ≥ 2`, and the
  nonadaptive first-stage constants `Cfirst = a / (1 - (1-a)^m)` and `Bfirst`;
* `RefinedParams`: the explicit numerical hypotheses under which the finite argument
  (`refined_finite`) reaches a contradiction;
* the paper's parameter choices (`thetaP`, `epsP`, `ellP`, `zP`, `tP`, `mP`) with the
  inflation constant `C = 20`, and the explicit bound `X1` they certify.

Throughout `R = W - K + 1`, `M = ln R`, `A = ln (α R)`, `n = d - 1`; thresholds `t k` are
indexed as in the paper (`t 1 = a`). -/

namespace AdaptiveSearch

open Finset

/-! ## Stage constants -/

/-- `σ_k = ∑_{ℓ=1}^{k-1} √(t_ℓ / t_k)`. -/
noncomputable def sigmaS (t : ℕ → ℝ) (k : ℕ) : ℝ := ∑ ℓ ∈ Ico 1 k, Real.sqrt (t ℓ / t k)

/-- The profile coefficient of stage `k ≥ 2` (finite simulation with `m` copies). -/
noncomputable def Cstage (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  t k * Real.exp (sigmaS t k) * (1 + sigmaS t k + 1 / ((m : ℝ) * t k))

/-- The transcript correction `𝔼 ln Z_B` of a stage `k ≥ 2` (exposure bound `κ`). -/
noncomputable def Bstage (κ M : ℝ) (m : ℕ) : ℝ :=
  Real.log 4.4 + 2 * m * κ * (Real.log 5 + M / 2)

/-- The first-stage coefficient `a / (1 - (1-a)^m)` of `m` independent first batches. -/
noncomputable def Cfirst (a : ℝ) (m : ℕ) : ℝ := a / (1 - (1 - a) ^ m)

/-- The first-stage transcript correction (cap `h` on the exposed variance fraction). -/
noncomputable def Bfirst (a h M : ℝ) (m : ℕ) : ℝ :=
  Real.log (4.4 / Real.sqrt h) + 2 * h * Real.exp (m * a) * (Real.log 5 + M / 2)

/-- The numerical hypotheses of the finite argument for Theorem 4.  With
`a = t 1 = (1+3ε) T / R`, `a₀ = (1+3ε)/(ε R)`, `s = α - 4096 a / ε²`:
stage 1 uses the threshold `t 2 - a/h` for the modified first-batch test, stages
`2 ≤ k < d` the threshold `t (k+1)`, the output stage the threshold `s`; each stage costs
at most `1/(8d)` of slice probability. -/
structure RefinedParams (R α ε T : ℝ) (d : ℕ) (t : ℕ → ℝ) (m : ℕ → ℕ) (h : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  T_pos : 0 < T
  a_lt_one : (1 + 3 * ε) * T / R < 1
  h_pos : 0 < h
  h_le_one : h ≤ 1
  t_one : t 1 = (1 + 3 * ε) * T / R
  t_pos : ∀ k, 1 ≤ k → k ≤ d → 0 < t k
  t_mono : ∀ k, 1 ≤ k → k < d → t k ≤ t (k + 1)
  m_pos : ∀ k, 1 ≤ k → k ≤ d → 1 ≤ m k
  first_gap : Cfirst (t 1) (m 1) ≤ t 2 - t 1 / h - t 1
  first_exp : R * Real.exp (Bfirst (t 1) h (Real.log R) (m 1) -
      psi (t 2 - t 1 / h) (t 1) / Cfirst (t 1) (m 1)) ≤ 1 / (8 * d)
  stage_gap : ∀ k, 2 ≤ k → k < d → Cstage t (m k) k ≤ t (k + 1) - t 1
  stage_exp : ∀ k, 2 ≤ k → k < d → R * Real.exp (Bstage (4 * t 1 / ε) (Real.log R) (m k) -
      psi (t (k + 1)) (t 1) / Cstage t (m k) k) ≤ 1 / (8 * d)
  out_gap : Cstage t (m d) d ≤ (α - 4096 * t 1 / ε ^ 2) - (1 + 3 * ε) / (ε * R)
  out_exp : R * Real.exp (Bstage (4 * t 1 / ε) (Real.log R) (m d) -
      psi (α - 4096 * t 1 / ε ^ 2) ((1 + 3 * ε) / (ε * R)) / Cstage t (m d) d) ≤ 1 / (8 * d)

/-! ## The paper's parameter choices -/

/-- `θ = r_1^{-1/3}`. -/
noncomputable def thetaP (M : ℝ) : ℝ := rseq M 1 ^ (-(1 / 3 : ℝ))

/-- `ε = max(θ, 1/A)`. -/
noncomputable def epsP (M A : ℝ) : ℝ := max (thetaP M) (1 / A)

/-- `l = ln(8d)/M`. -/
noncomputable def ellP (M : ℝ) (d : ℕ) : ℝ := Real.log (8 * d) / M

/-- `z_1 = θ + l`, `z_k = r_{k-1}^{-1/2} + (ε U_{k-1})^{-1/2} + l` for `k ≥ 2`. -/
noncomputable def zP (M A : ℝ) (d k : ℕ) : ℝ :=
  if k ≤ 1 then thetaP M + ellP M d
  else 1 / Real.sqrt (rseq M (k - 1)) + 1 / Real.sqrt (epsP M A * Useq M (k - 1)) + ellP M d

/-- Thresholds `t_1 = a`, `t_{k+1} = r_k (1 + 20 z_k) t_k`. -/
noncomputable def tP (M A a : ℝ) (d k : ℕ) : ℝ :=
  a * ∏ i ∈ Ico 1 k, (rseq M i * (1 + 20 * zP M A d i))

/-- Sample sizes `m_1 = ⌈ln r_1 / (3a)⌉`, `m_k = ⌈√(ε / (a t_k))⌉`. -/
noncomputable def mP (M A a : ℝ) (d k : ℕ) : ℕ :=
  if k ≤ 1 then ⌈Real.log (rseq M 1) / (3 * a)⌉₊
  else ⌈Real.sqrt (epsP M A / (a * tP M A a d k))⌉₊

/-- `n √(n ln(eM/n) / M)`. -/
noncomputable def LamP (M : ℝ) (n : ℕ) : ℝ :=
  n * Real.sqrt (n * Real.log (Real.exp 1 * M / n) / M)

/-- The exponent of Theorem 4: `θ + ln(eA)/A + n √(n ln(eM/n)/M)`. -/
noncomputable def XiP (M A : ℝ) (n : ℕ) : ℝ :=
  thetaP M + Real.log (Real.exp 1 * A) / A + LamP M n

/-- The loss `c_o (θ + ln(eA)/A) + 20 z_d` of the output stage (`c_o = 16384`). -/
noncomputable def YP (M A : ℝ) (n : ℕ) : ℝ :=
  16384 * (thetaP M + Real.log (Real.exp 1 * A) / A) + 20 * zP M A (n + 1) (n + 1)

/-- The bound certified by the parameter choices:
`α β R (1 - Y) / ((1+3ε) U_n ∏_{k=1}^n (1 + 20 z_k))`. -/
noncomputable def X1 (R α : ℝ) (n : ℕ) : ℝ :=
  α * (Real.log (α * R) / Real.log R) * R * (1 - YP (Real.log R) (Real.log (α * R)) n) /
    ((1 + 3 * epsP (Real.log R) (Real.log (α * R))) * Useq (Real.log R) n *
      ∏ k ∈ Icc 1 n, (1 + 20 * zP (Real.log R) (Real.log (α * R)) (n + 1) k))

end AdaptiveSearch
