module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

/-!
# Core Formalized Lemmas for Quantum Arbitrary-Gate Wire Lower Bounds (`PEER28`)

This file formalizes the core operator-inequality, Fourier/inner-product, combinatorial,
and Möbius-inversion lemmas underlying `PEER28`:

1. **Choi-Order Cauchy–Schwarz Bound**
   (`choi_schmidt_quadratic_le_rank`, `choi_psd_domination`).
2. **Sequential Wide-Gate Domination**
   (`wide_gate_domination_pow`, `wide_gate_scaled_prob_nonneg`).
3. **Zero-Cancellation Uniform-`Z` Inner-Product Identity**
   (`uniform_inner_product_eq_indicator`, `uniform_inner_product_avg_eq_prob`,
    `uniform_inner_product_nonneg`).
4. **Wide-Gate Counting Bound**
   (`wide_gate_count_le`, `wide_gate_count_le_eps_nu`).
5. **Two-Stage Exponent Tradeoffs**
   (`aks_exponent_bound`, `batcher_exponent_bound`).
6. **Exact Möbius Inversion on `{0,1}^r` and `ℓ₁`-Norm Bounds**
   (`mobius_inversion_bool`, `mobius_coeff_abs_le`, `mobius_l1_norm_le_three_pow`,
    `or_mobius_l1_norm_le_two_pow`, `and_mobius_l1_norm_le_two_pow`).
7. **Depth-4 Tradeoff Bound**
   (`depth4_tradeoff_ineq`).
-/

namespace QuantumArbitraryWires

open Finset BigOperators

/-! ## Section 1: Choi-Order Cauchy–Schwarz Bound -/

section ChoiBound

/-- **Choi-Order Cauchy–Schwarz Bound (unit-norm Schmidt form).**
For any complex linear map `M : V →ₗ[ℂ] H` (representing the square root of a PSD
Choi-like operator `J = M^* M` with quadratic form `v^* J v = ‖M v‖^2`) and any finite
decomposition `v = ∑ k : Fin r, lam k • u k` with `∑ k, ‖lam k‖^2 = 1` and
`‖M (u k)‖^2 ≤ 1` for all `k`, we have `‖M v‖^2 ≤ r`. -/
theorem choi_schmidt_quadratic_le_rank
    {V H : Type*}
    [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (M : V →ₗ[ℂ] H) (r : ℕ) (lam : Fin r → ℂ) (u : Fin r → V) (v : V)
    (hv : v = ∑ k : Fin r, lam k • u k)
    (hlam : ∑ k : Fin r, ‖lam k‖ ^ 2 = 1)
    (hu : ∀ k : Fin r, ‖M (u k)‖ ^ 2 ≤ 1) :
    ‖M v‖ ^ 2 ≤ (r : ℝ) := by
  have hMv : M v = ∑ k : Fin r, lam k • M (u k) := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact M.map_smul (lam k) (u k)
  have htri : ‖M v‖ ≤ ∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖ := by
    rw [hMv]
    calc
      ‖∑ k : Fin r, lam k • M (u k)‖
          ≤ ∑ k : Fin r, ‖lam k • M (u k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_smul (lam k) (M (u k))
  have hsq : ‖M v‖ ^ 2 ≤ (∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs :
      (∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖) ^ 2 ≤
        (∑ k : Fin r, ‖lam k‖ ^ 2) * (∑ k : Fin r, ‖M (u k)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖lam k‖) (fun k => ‖M (u k)‖)
  have hsum_u : ∑ k : Fin r, ‖M (u k)‖ ^ 2 ≤ (r : ℝ) := by
    calc
      ∑ k : Fin r, ‖M (u k)‖ ^ 2 ≤ ∑ _k : Fin r, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hu k
      _ = (r : ℝ) := by simp
  calc
    ‖M v‖ ^ 2 ≤ (∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖) ^ 2 := hsq
    _ ≤ (∑ k : Fin r, ‖lam k‖ ^ 2) * (∑ k : Fin r, ‖M (u k)‖ ^ 2) := hcs
    _ = 1 * (∑ k : Fin r, ‖M (u k)‖ ^ 2) := by rw [hlam]
    _ = ∑ k : Fin r, ‖M (u k)‖ ^ 2 := one_mul _
    _ ≤ (r : ℝ) := hsum_u

/-- **Choi PSD Domination (`v^* (d_out · I - J) v ≥ 0`).**
For any unnormalized vector `v = ∑ k : Fin r, lam k • u k` with `r ≤ d_out`,
total weight `c = ∑ k, ‖lam k‖^2`, and `‖M (u k)‖^2 ≤ 1`, we have
`(d_out : ℝ) * c - ‖M v‖^2 ≥ 0`. -/
theorem choi_psd_domination
    {V H : Type*}
    [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (M : V →ₗ[ℂ] H) (r d_out : ℕ) (hr : r ≤ d_out)
    (lam : Fin r → ℂ) (u : Fin r → V) (v : V) (c : ℝ)
    (hv : v = ∑ k : Fin r, lam k • u k)
    (hlam : ∑ k : Fin r, ‖lam k‖ ^ 2 = c)
    (hu : ∀ k : Fin r, ‖M (u k)‖ ^ 2 ≤ 1) :
    0 ≤ (d_out : ℝ) * c - ‖M v‖ ^ 2 := by
  have hc_nonneg : 0 ≤ c := by
    rw [← hlam]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hMv : M v = ∑ k : Fin r, lam k • M (u k) := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => M.map_smul (lam k) (u k)
  have htri : ‖M v‖ ≤ ∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖ := by
    rw [hMv]
    calc
      ‖∑ k : Fin r, lam k • M (u k)‖
          ≤ ∑ k : Fin r, ‖lam k • M (u k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_smul (lam k) (M (u k))
  have hcs :
      (∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖) ^ 2 ≤
        (∑ k : Fin r, ‖lam k‖ ^ 2) * (∑ k : Fin r, ‖M (u k)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖lam k‖) (fun k => ‖M (u k)‖)
  have hsum_u : ∑ k : Fin r, ‖M (u k)‖ ^ 2 ≤ (d_out : ℝ) := by
    calc
      ∑ k : Fin r, ‖M (u k)‖ ^ 2 ≤ ∑ _k : Fin r, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hu k
      _ = (r : ℝ) := by simp
      _ ≤ (d_out : ℝ) := Nat.cast_le.mpr hr
  have hle : ‖M v‖ ^ 2 ≤ (d_out : ℝ) * c := by
    calc
      ‖M v‖ ^ 2 ≤ (∑ k : Fin r, ‖lam k‖ * ‖M (u k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k : Fin r, ‖lam k‖ ^ 2) * (∑ k : Fin r, ‖M (u k)‖ ^ 2) := hcs
      _ = c * (∑ k : Fin r, ‖M (u k)‖ ^ 2) := by rw [hlam]
      _ ≤ c * (d_out : ℝ) := mul_le_mul_of_nonneg_left hsum_u hc_nonneg
      _ = (d_out : ℝ) * c := mul_comm _ _
  linarith

end ChoiBound

/-! ## Section 2: Sequential Wide-Gate Domination -/

section WideGateDomination

/-- If the number of replaced wide gates satisfies `m ≤ ε₀ * ν / 4`, then
`(1/4)^m ≥ 2^(-ε₀ * ν / 2)`. -/
theorem wide_gate_domination_pow (ε₀ ν : ℝ) (m : ℕ)
    (hm : (m : ℝ) ≤ ε₀ * ν / 4) :
    (2 : ℝ) ^ (-(ε₀ * ν / 2)) ≤ (1 / 4 : ℝ) ^ m := by
  have hpow : (1 / 4 : ℝ) ^ m = (2 : ℝ) ^ (-(2 * (m : ℝ))) := by
    have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h14, ← Real.rpow_natCast ((2 : ℝ) ^ (-2 : ℝ)) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hpow]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  linarith

/-- Replacing `m` wide gates of output dimension `d_out` preserves nonnegativity of
any nonnegative acceptance probability `p ≥ 0`. -/
theorem wide_gate_scaled_prob_nonneg (d_out : ℝ) (m : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    0 ≤ (1 / d_out ^ 2) ^ m * p := by
  have h1 : 0 ≤ (1 / d_out ^ 2) ^ m := by
    exact pow_nonneg (div_nonneg zero_le_one (sq_nonneg d_out)) m
  exact mul_nonneg h1 hp

end WideGateDomination

/-! ## Section 3: Zero-Cancellation Uniform-`Z` Inner-Product Identity -/

section UniformInnerProduct

/-- Integer Hamming inner product of two Boolean vectors `a, b : Fin ν → Bool`. -/
def boolDot {ν : ℕ} (a b : Fin ν → Bool) : ℕ :=
  ∑ i : Fin ν, if (a i && b i) then 1 else 0

/-- **Zero-Cancellation Uniform-`Z` Inner-Product Identity.**
Summing `(-1)^(dot(u ⊕ v, z))` over all `z : Fin ν → Bool` yields `2^ν` if `u = v`
and `0` otherwise. -/
theorem uniform_inner_product_eq_indicator {ν : ℕ} (u v : Fin ν → Bool) :
    (∑ z : Fin ν → Bool,
        (-1 : ℝ) ^ boolDot (fun i => xor (u i) (v i)) z) =
      if u = v then (2 : ℝ) ^ ν else 0 := by
  have hrew :
      (∑ z : Fin ν → Bool, (-1 : ℝ) ^ boolDot (fun i => xor (u i) (v i)) z) =
        ∑ z : Fin ν → Bool, ∏ i : Fin ν,
          (-1 : ℝ) ^ (if (xor (u i) (v i) && z i) then 1 else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold boolDot
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hrew]
  have hswap :
      (∑ z : Fin ν → Bool, ∏ i : Fin ν,
          (-1 : ℝ) ^ (if (xor (u i) (v i) && z i) then 1 else 0)) =
        ∏ i : Fin ν, ∑ b : Bool,
          (-1 : ℝ) ^ (if (xor (u i) (v i) && b) then 1 else 0) :=
    (Fintype.prod_sum
      (fun (i : Fin ν) (b : Bool) =>
        (-1 : ℝ) ^ (if (xor (u i) (v i) && b) then 1 else 0))).symm
  rw [hswap]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and, Bool.false_eq_true,
      pow_zero, Fintype.sum_bool]
    norm_num
  · simp only [huv, ↓reduceIte]
    have hex : ∃ i : Fin ν, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hxor : xor (u i₀) (v i₀) = true := by
      cases hu : u i₀ <;> cases hv : v i₀ <;> simp_all
    simp [hxor]

/-- **Exact Average Correlation = Exact-Match Probability.**
For any output distribution `p : (Fin ν → Bool) → ℝ` and target `target : Fin ν → Bool`,
the uniform average over `z` of the inner-product correlation equals `p target`. -/
theorem uniform_inner_product_avg_eq_prob {ν : ℕ}
    (p : (Fin ν → Bool) → ℝ) (target : Fin ν → Bool) :
    ((2 : ℝ)⁻¹ ^ ν) *
        ∑ z : Fin ν → Bool, ∑ y : Fin ν → Bool,
          p y * (-1 : ℝ) ^ boolDot (fun i => xor (y i) (target i)) z =
      p target := by
  rw [Finset.sum_comm]
  have hinner :
      (∑ y : Fin ν → Bool, ∑ z : Fin ν → Bool,
          p y * (-1 : ℝ) ^ boolDot (fun i => xor (y i) (target i)) z) =
        ∑ y : Fin ν → Bool, p y * (if y = target then (2 : ℝ) ^ ν else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, uniform_inner_product_eq_indicator y target]
  rw [hinner]
  have hcollapse :
      (∑ y : Fin ν → Bool, p y * (if y = target then (2 : ℝ) ^ ν else 0)) =
        p target * (2 : ℝ) ^ ν := by
    rw [Finset.sum_eq_single target]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hmem
      exact absurd (Finset.mem_univ target) hmem
  rw [hcollapse]
  have h2ne : (2 : ℝ) ^ ν ≠ 0 := pow_ne_zero ν (by norm_num)
  rw [inv_pow]
  field_simp [h2ne]

/-- **Zero-Cancellation Nonnegativity Corollary.**
For any nonnegative output weights `p y ≥ 0` (including arbitrary junk-state distributions
`σ_junk`), the uniform-`Z` average inner-product correlation is always `≥ 0`. -/
theorem uniform_inner_product_nonneg {ν : ℕ}
    (p : (Fin ν → Bool) → ℝ) (target : Fin ν → Bool)
    (hp : ∀ y, 0 ≤ p y) :
    0 ≤ ((2 : ℝ)⁻¹ ^ ν) *
        ∑ z : Fin ν → Bool, ∑ y : Fin ν → Bool,
          p y * (-1 : ℝ) ^ boolDot (fun i => xor (y i) (target i)) z := by
  rw [uniform_inner_product_avg_eq_prob]
  exact hp target

end UniformInnerProduct

/-! ## Section 4: Wide-Gate Counting Bound -/

section WideGateCounting

/-- **Wide-Gate Counting Bound.**
For any finite gate set `G` with fan-ins `r : ι → ℕ` summing to at most `W`,
the number of gates with fan-in strictly exceeding `q` satisfies
`#{g ∈ G : r g > q} * q ≤ W`. -/
theorem wide_gate_count_le {ι : Type*} (G : Finset ι) (r : ι → ℕ) (W q : ℕ)
    (hW : ∑ g ∈ G, r g ≤ W) :
    (G.filter (fun g => q < r g)).card * q ≤ W := by
  calc
    (G.filter (fun g => q < r g)).card * q
        = ∑ _g ∈ G.filter (fun g => q < r g), q := by simp
    _ ≤ ∑ g ∈ G.filter (fun g => q < r g), r g := by
        refine Finset.sum_le_sum fun g hg => ?_
        exact le_of_lt (Finset.mem_filter.mp hg).2
    _ ≤ ∑ g ∈ G, r g :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ G)
    _ ≤ W := hW

/-- **Wide-Gate Count `≤ ε₀ ν / 4`.**
If total wires `W ≤ A ν` and the fan-in threshold satisfies `q ≥ 4 A / ε₀` (with `q > 0`,
`ε₀ > 0`), then the number of wide gates (`r g > q`) is at most `ε₀ ν / 4`. -/
theorem wide_gate_count_le_eps_nu {ι : Type*} (G : Finset ι) (r : ι → ℕ)
    (W q : ℕ) (A ν ε₀ : ℝ)
    (hW : ∑ g ∈ G, r g ≤ W)
    (hW_le : (W : ℝ) ≤ A * ν)
    (hε₀ : 0 < ε₀)
    (hq_pos : 0 < (q : ℝ))
    (hq : 4 * A / ε₀ ≤ (q : ℝ))
    (hν : 0 ≤ ν) :
    ((G.filter (fun g => q < r g)).card : ℝ) ≤ ε₀ * ν / 4 := by
  have hcount_nat : (G.filter (fun g => q < r g)).card * q ≤ W :=
    wide_gate_count_le G r W q hW
  have hcount_real : ((G.filter (fun g => q < r g)).card : ℝ) * (q : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast hcount_nat
  have hq_mul : 4 * A ≤ ε₀ * (q : ℝ) := by
    have h := (div_le_iff₀ hε₀).mp hq
    linarith
  have hbound : ((G.filter (fun g => q < r g)).card : ℝ) * (4 * (q : ℝ)) ≤ (ε₀ * ν) * (q : ℝ) := by
    have h1 : ((G.filter (fun g => q < r g)).card : ℝ) * (q : ℝ) ≤ A * ν :=
      le_trans hcount_real hW_le
    have h2 : 4 * (A * ν) ≤ (ε₀ * (q : ℝ)) * ν := by
      have := mul_le_mul_of_nonneg_right hq_mul hν
      linarith
    linarith
  have hdiv : ((G.filter (fun g => q < r g)).card : ℝ) * 4 ≤ ε₀ * ν := by
    nlinarith
  linarith

end WideGateCounting

/-! ## Section 5: Two-Stage Exponent Tradeoffs -/

section ExponentTradeoffs

/-- **AKS / Depth-`O(log n)` Exponent Tradeoff (`A ≥ √(B / C)`).**
If `q ≤ C * A` and `q * A ≥ B` with `C, A, B > 0`, then `A ≥ √(B / C)`. -/
theorem aks_exponent_bound (A B C q : ℝ)
    (hA : 0 < A) (hC : 0 < C)
    (hq : q ≤ C * A) (hB : B ≤ q * A) :
    Real.sqrt (B / C) ≤ A := by
  have h1 : B ≤ C * A ^ 2 := by
    have : q * A ≤ (C * A) * A := mul_le_mul_of_nonneg_right hq (le_of_lt hA)
    nlinarith
  have h2 : B / C ≤ A ^ 2 := (div_le_iff₀ hC).mpr (by linarith)
  calc
    Real.sqrt (B / C) ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt h2
    _ = A := Real.sqrt_sq (le_of_lt hA)

/-- **Batcher / Depth-`O(log² n)` Exponent Tradeoff (`A ≥ (B / C²)^(1/3)`).**
If `0 ≤ q ≤ C * A` and `q² * A ≥ B` with `C, A, B > 0`, then `A ≥ (B / C²)^(1/3)`. -/
theorem batcher_exponent_bound (A B C q : ℝ)
    (hA : 0 < A) (hB0 : 0 < B) (hC : 0 < C) (hq0 : 0 ≤ q)
    (hq : q ≤ C * A) (hB : B ≤ q ^ 2 * A) :
    (B / C ^ 2) ^ ((1 : ℝ) / 3) ≤ A := by
  have hq2 : q ^ 2 ≤ (C * A) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have h1 : B ≤ C ^ 2 * A ^ 3 := by
    have hmul : q ^ 2 * A ≤ (C * A) ^ 2 * A :=
      mul_le_mul_of_nonneg_right hq2 (le_of_lt hA)
    nlinarith
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have h2 : B / C ^ 2 ≤ A ^ 3 := (div_le_iff₀ hC2).mpr (by linarith)
  have h3 : (B / C ^ 2) ^ ((1 : ℝ) / 3) ≤ (A ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
    refine Real.rpow_le_rpow (div_nonneg (le_of_lt hB0) (le_of_lt hC2)) ?_ (by norm_num)
    simpa [Real.rpow_natCast] using h2
  have hA3 : (A ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = A := by
    rw [← Real.rpow_mul (le_of_lt hA)]
    norm_num
  linarith

end ExponentTradeoffs

/-! ## Section 6: Exact Möbius Inversion on `{0,1}^r` and `ℓ₁`-Norm Bounds -/

section MobiusInversion

/-- Indicator Boolean vector `1_S : Fin r → Bool` of a subset `S : Finset (Fin r)`. -/
def indVec {r : ℕ} (S : Finset (Fin r)) : Fin r → Bool :=
  fun a => decide (a ∈ S)

/-- Multilinear monomial `∏_{a ∈ T} y_a` on `{0,1}^r`. -/
def boolMonomial {r : ℕ} (T : Finset (Fin r)) (y : Fin r → Bool) : ℝ :=
  ∏ a ∈ T, if y a then (1 : ℝ) else 0

/-- Möbius coefficient `c_T = ∑_{S ⊆ T} (-1)^(|T| - |S|) g(1_S)`. -/
def mobiusCoeff {r : ℕ} (g : (Fin r → Bool) → ℝ) (T : Finset (Fin r)) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * g (indVec S)

/-- Alternating powerset sum `∑_{U ⊆ A} (-1)^|U| = 1` if `A = ∅`, else `0`. -/
private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card) = if A = ∅ then 1 else 0 := by
  have hprod : ∏ _a ∈ A, (1 + (-1 : ℝ)) = ∑ U ∈ A.powerset, ∏ _a ∈ U, (-1 : ℝ) :=
    Finset.prod_one_add (f := fun _ => (-1 : ℝ)) A
  have hsum : (∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card) = ∏ _a ∈ A, (1 + (-1 : ℝ)) := by
    rw [hprod]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp
  rw [hsum]
  by_cases hA : A = ∅
  · subst hA; simp
  · simp only [hA, ↓reduceIte]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact Finset.prod_eq_zero ha (by norm_num)

/-- Helper: `boolMonomial T y = 1` if `T ⊆ supp(y)`, else `0`. -/
private lemma boolMonomial_eq_ite {r : ℕ} (T : Finset (Fin r)) (y : Fin r → Bool) :
    boolMonomial T y = if T ⊆ Finset.univ.filter (fun a => y a = true) then 1 else 0 := by
  unfold boolMonomial
  by_cases hsub : T ⊆ Finset.univ.filter (fun a => y a = true)
  · simp only [hsub, ↓reduceIte]
    refine Finset.prod_eq_one fun a ha => ?_
    have hya : y a = true := (Finset.mem_filter.mp (hsub ha)).2
    simp [hya]
  · simp only [hsub, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨a, haT, haNot⟩
    have hya : y a ≠ true := by
      intro htrue
      exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, htrue⟩)
    refine Finset.prod_eq_zero haT ?_
    simp [hya]

/-- **Exact Möbius Inversion on `{0,1}^r`.**
Every function `g : (Fin r → Bool) → ℝ` is exactly represented by its multilinear
Möbius expansion `∑_T c_T · ∏_{a ∈ T} y_a`. -/
theorem mobius_inversion_bool {r : ℕ} (g : (Fin r → Bool) → ℝ) (y : Fin r → Bool) :
    g y = ∑ T : Finset (Fin r), mobiusCoeff g T * boolMonomial T y := by
  set Y : Finset (Fin r) := Finset.univ.filter (fun a => y a = true)
  have hy_eq : indVec Y = y := by
    funext a
    simp [indVec, Y]
  have h1 :
      (∑ T : Finset (Fin r), mobiusCoeff g T * boolMonomial T y) =
        ∑ T ∈ Y.powerset, mobiusCoeff g T := by
    calc
      ∑ T : Finset (Fin r), mobiusCoeff g T * boolMonomial T y
          = ∑ T : Finset (Fin r), if T ⊆ Y then mobiusCoeff g T else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [boolMonomial_eq_ite]
            split_ifs <;> ring
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin r) => T ⊆ Y), mobiusCoeff g T := by
            rw [Finset.sum_filter]
      _ = ∑ T ∈ Y.powerset, mobiusCoeff g T := by
            congr 1
            ext T
            simp
  rw [h1]
  unfold mobiusCoeff
  have hswap :
      (∑ T ∈ Y.powerset, ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * g (indVec S)) =
        ∑ S ∈ Y.powerset, g (indVec S) *
          ∑ T ∈ Y.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T.card - S.card) := by
    trans ∑ T ∈ Y.powerset, ∑ S ∈ Y.powerset,
        if S ⊆ T then (-1 : ℝ) ^ (T.card - S.card) * g (indVec S) else 0
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hST
        exact ⟨hST.trans (Finset.mem_powerset.mp hT), hST⟩
      · intro h
        exact h.2
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => mul_comm _ _
  rw [hswap]
  have hinner :
      ∀ S ∈ Y.powerset,
        (∑ T ∈ Y.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T.card - S.card)) =
          if S = Y then 1 else 0 := by
    intro S hSY
    have hSY' : S ⊆ Y := Finset.mem_powerset.mp hSY
    have hbij :
        (∑ T ∈ Y.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T.card - S.card)) =
          ∑ U ∈ (Y \ S).powerset, (-1 : ℝ) ^ U.card := by
      refine Finset.sum_bij (fun T _ => T \ S) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 le_rfl
      · intro T₁ hT₁ T₂ hT₂ hEq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have h1' : T₁ = (T₁ \ S) ∪ S := (Finset.sdiff_union_of_subset hT₁.2).symm
        have h2' : T₂ = (T₂ \ S) ∪ S := (Finset.sdiff_union_of_subset hT₂.2).symm
        rw [h1', h2', hEq]
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        refine ⟨U ∪ S, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hSY',
            Finset.subset_union_right⟩
        · have hdisj : Disjoint U S :=
            Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff_of_subset hT.2]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : Y \ S = ∅ ↔ S = Y := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hSY' h, fun h => h ▸ le_rfl⟩
    by_cases h : S = Y
    · simp [h]
    · have hne : Y \ S ≠ ∅ := fun hemp => h (hiff.mp hemp)
      simp [h, hne]
  have hfinal :
      (∑ S ∈ Y.powerset, g (indVec S) *
          ∑ T ∈ Y.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T.card - S.card)) =
        g (indVec Y) := by
    rw [Finset.sum_eq_single Y]
    · rw [hinner Y (Finset.mem_powerset.mpr le_rfl)]
      simp
    · intro S hSY hne
      rw [hinner S hSY]
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr le_rfl) hnot
  rw [hfinal, hy_eq]

/-- **Per-Coefficient Möbius Bound.**
If `|g y| ≤ 1` for all `y : Fin r → Bool`, then `|c_T| ≤ 2^|T|`. -/
theorem mobius_coeff_abs_le {r : ℕ} (g : (Fin r → Bool) → ℝ)
    (hg : ∀ y, |g y| ≤ 1) (T : Finset (Fin r)) :
    |mobiusCoeff g T| ≤ (2 : ℝ) ^ T.card := by
  unfold mobiusCoeff
  calc
    |∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * g (indVec S)|
        ≤ ∑ S ∈ T.powerset, |(-1 : ℝ) ^ (T.card - S.card) * g (indVec S)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ T.powerset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hg (indVec S)
    _ = (T.powerset.card : ℝ) := by simp
    _ = (2 : ℝ) ^ T.card := by
          rw [Finset.card_powerset]
          norm_cast

/-- **Universal Möbius `ℓ₁`-Norm Bound `≤ 3^r`.**
For any bounded function `g : (Fin r → Bool) → ℝ` with `|g y| ≤ 1`,
the sum of absolute Möbius coefficients is at most `3^r`. -/
theorem mobius_l1_norm_le_three_pow {r : ℕ} (g : (Fin r → Bool) → ℝ)
    (hg : ∀ y, |g y| ≤ 1) :
    (∑ T : Finset (Fin r), |mobiusCoeff g T|) ≤ (3 : ℝ) ^ r := by
  have hsum2 : (∑ T : Finset (Fin r), (2 : ℝ) ^ T.card) = (3 : ℝ) ^ r := by
    have hprod :
        ∏ _a : Fin r, (1 + (2 : ℝ)) =
          ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ∏ _a ∈ T, (2 : ℝ) :=
      Finset.prod_one_add (f := fun _ => (2 : ℝ)) (Finset.univ : Finset (Fin r))
    have hpow : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by
      ext T; simp
    rw [hpow] at hprod
    calc
      ∑ T : Finset (Fin r), (2 : ℝ) ^ T.card
          = ∑ T : Finset (Fin r), ∏ _a ∈ T, (2 : ℝ) := by
            refine Finset.sum_congr rfl fun T _ => by simp
      _ = ∏ _a : Fin r, (1 + (2 : ℝ)) := hprod.symm
      _ = (3 : ℝ) ^ r := by norm_num
  calc
    (∑ T : Finset (Fin r), |mobiusCoeff g T|)
        ≤ ∑ T : Finset (Fin r), (2 : ℝ) ^ T.card :=
          Finset.sum_le_sum fun T _ => mobius_coeff_abs_le g hg T
    _ = (3 : ℝ) ^ r := hsum2

/-- The `r`-ary Boolean `OR_r` function valued in `{0, 1} ⊆ ℝ`. -/
def orBool {r : ℕ} (y : Fin r → Bool) : ℝ :=
  if ∃ a : Fin r, y a = true then 1 else 0

/-- The `r`-ary Boolean `AND_r` function valued in `{0, 1} ⊆ ℝ`. -/
def andBool {r : ℕ} (y : Fin r → Bool) : ℝ :=
  if ∀ a : Fin r, y a = true then 1 else 0

/-- **Sharpened Inclusion–Exclusion `ℓ₁`-Norm Bound for `OR_r` (`≤ 2^r`).**
The Möbius `ℓ₁`-norm of `OR_r` is exactly `2^r - 1 ≤ 2^r`. -/
theorem or_mobius_l1_norm_le_two_pow (r : ℕ) :
    (∑ T : Finset (Fin r), |mobiusCoeff (orBool (r := r)) T|) ≤ (2 : ℝ) ^ r := by
  have hcoeff : ∀ T : Finset (Fin r),
      |mobiusCoeff (orBool (r := r)) T| ≤ 1 := by
    intro T
    unfold mobiusCoeff
    by_cases hT : T = ∅
    · subst hT
      have h0 : orBool (indVec (∅ : Finset (Fin r))) = 0 := by
        unfold orBool indVec
        simp
      simp [h0]
    · have hterm :
          ∀ S ∈ T.powerset,
            (-1 : ℝ) ^ (T.card - S.card) * orBool (indVec S) =
              if S = ∅ then 0 else (-1 : ℝ) ^ (T.card - S.card) := by
        intro S _
        by_cases hS : S = ∅
        · subst hS
          have h0 : orBool (indVec (∅ : Finset (Fin r))) = 0 := by
            unfold orBool indVec
            simp
          simp [h0]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          have hor : orBool (indVec S) = 1 := by
            unfold orBool indVec
            exact ite_eq_left ⟨a, by simp [ha]⟩
          simp [hS, hor]
      have hsum_all :
          (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card)) = 0 := by
        have hbij :
            (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card)) =
              ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card := by
          refine Finset.sum_bij (fun S _ => T \ S) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset
          · intro S₁ hS₁ S₂ hS₂ hEq
            simp only [Finset.mem_powerset] at hS₁ hS₂
            have h1 := Finset.sdiff_sdiff_eq_self hS₁
            have h2 := Finset.sdiff_sdiff_eq_self hS₂
            rw [← h1, ← h2, hEq]
          · intro U hU
            simp only [Finset.mem_powerset] at hU
            exact ⟨T \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self hU⟩
          · intro S hS
            rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
        rw [hbij, sum_powerset_neg_one_pow]
        simp [hT]
      have hval :
          (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * orBool (indVec S)) =
            -((-1 : ℝ) ^ T.card) := by
        have hsplit :
            (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card)) =
              (-1 : ℝ) ^ (T.card - (∅ : Finset (Fin r)).card) +
                ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - S.card) :=
          (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T)).symm
        have hsum_or :
            (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * orBool (indVec S)) =
              ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - S.card) := by
          rw [Finset.sum_congr rfl hterm]
          rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
          simp [hne]
        rw [hsum_or]
        simp only [Finset.card_empty, Nat.sub_zero] at hsplit
        linarith
      rw [hval, abs_neg, abs_pow, abs_neg, abs_one, one_pow]
  calc
    (∑ T : Finset (Fin r), |mobiusCoeff (orBool (r := r)) T|)
        ≤ ∑ _T : Finset (Fin r), (1 : ℝ) :=
          Finset.sum_le_sum fun T _ => hcoeff T
    _ = (Fintype.card (Finset (Fin r)) : ℝ) := by simp
    _ = (2 : ℝ) ^ r := by
          rw [Fintype.card_finset, Fintype.card_fin]
          norm_cast

/-- **Sharpened Inclusion–Exclusion `ℓ₁`-Norm Bound for `AND_r` (`≤ 2^r`).**
The Möbius `ℓ₁`-norm of `AND_r` is `1 ≤ 2^r`. -/
theorem and_mobius_l1_norm_le_two_pow (r : ℕ) :
    (∑ T : Finset (Fin r), |mobiusCoeff (andBool (r := r)) T|) ≤ (2 : ℝ) ^ r := by
  have hcoeff : ∀ T : Finset (Fin r),
      mobiusCoeff (andBool (r := r)) T = if T = Finset.univ then 1 else 0 := by
    intro T
    unfold mobiusCoeff
    by_cases hT : T = Finset.univ
    · subst hT
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single Finset.univ]
      · have hand : andBool (indVec (Finset.univ : Finset (Fin r))) = 1 := by
          simp [andBool, indVec]
        simp [hand]
      · intro S _ hSne
        have hand0 : andBool (indVec S) = 0 := by
          unfold andBool indVec
          refine ite_eq_right ?_
          intro hall
          apply hSne
          ext a
          simp [of_decide_eq_true (hall a)]
        simp [hand0]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr le_rfl) hnot
    · simp only [hT, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSne : S ≠ Finset.univ := by
        intro hEq
        subst hEq
        exact hT (Finset.eq_univ_of_forall fun a => Finset.mem_powerset.mp hS (Finset.mem_univ a))
      have hand0 : andBool (indVec S) = 0 := by
        unfold andBool indVec
        refine ite_eq_right ?_
        intro hall
        apply hSne
        ext a
        simp [of_decide_eq_true (hall a)]
      simp [hand0]
  have hsum : (∑ T : Finset (Fin r), |mobiusCoeff (andBool (r := r)) T|) = 1 := by
    rw [Finset.sum_eq_single Finset.univ]
    · rw [hcoeff Finset.univ]; simp
    · intro T _ hne; rw [hcoeff T]; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

end MobiusInversion

/-! ## Section 7: Depth-4 Tradeoff Bound -/

section Depth4Tradeoff

/-- **Depth-4 Tradeoff Bound.**
If `S > 0`, `ε₀ > 0`, `ν ≥ n / 6`, and
`1/2 ≤ 2 * S * 3^r * 2^(-ε₀ * ν / 2)`, then
`log₂ S + (log₂ 3) * r ≥ (ε₀ / 12) * n - 2`. -/
theorem depth4_tradeoff_ineq (S ε₀ ν n : ℝ) (r : ℕ)
    (hS : 0 < S) (hε₀ : 0 < ε₀) (hν : n / 6 ≤ ν)
    (hineq : (1 / 2 : ℝ) ≤ 2 * S * (3 : ℝ) ^ r * (2 : ℝ) ^ (-(ε₀ * ν / 2))) :
    ε₀ / 12 * n - 2 ≤ Real.logb 2 S + Real.logb 2 3 * (r : ℝ) := by
  have h12_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ε₀ * ν / 2)) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hlog_le :
      Real.logb 2 (1 / 2 : ℝ) ≤
        Real.logb 2 (2 * S * (3 : ℝ) ^ r * (2 : ℝ) ^ (-(ε₀ * ν / 2))) :=
    Real.logb_le_logb_of_le h2_gt1 h12_pos hineq
  have hlog_lhs : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one h2_gt1]
  have hlog_rhs :
      Real.logb 2 (2 * S * (3 : ℝ) ^ r * (2 : ℝ) ^ (-(ε₀ * ν / 2))) =
        1 + Real.logb 2 S + Real.logb 2 3 * (r : ℝ) - ε₀ * ν / 2 := by
    rw [Real.logb_mul (by positivity) (ne_of_gt h2pow_pos)]
    rw [Real.logb_mul (by positivity) (ne_of_gt h3r_pos)]
    rw [Real.logb_mul (by norm_num) (ne_of_gt hS)]
    rw [Real.logb_self_eq_one h2_gt1]
    rw [Real.logb_pow]
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hν_mul : ε₀ * (n / 6) ≤ ε₀ * ν := mul_le_mul_of_nonneg_left hν (le_of_lt hε₀)
  linarith

end Depth4Tradeoff

end QuantumArbitraryWires
