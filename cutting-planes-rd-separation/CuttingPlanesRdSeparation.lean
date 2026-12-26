module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Cutting Planes vs. Bounded-Weight `R(d)-CP*` Separation (`PEER35`)

Formal verification of the combinatorial domain counts, exact-fiber row/shift and
dense-column exception budgets, generalized fan-in `F` spread parameter bound,
exact Alice-side linear-sum cardinality bounds, simultaneous size-weight-width
tradeoff corollaries, and exact-fiber product-rectangle membership.
-/

namespace CuttingPlanesRdSeparation

open scoped BigOperators

/-! ### 1. Combinatorial Domain Counts -/

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k ≤ k.factorial * n.choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  have h2 : k.factorial * n.choose k = n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    n.choose k ≤ k.factorial * n.choose k := h1
    _ = n.descFactorial k := h2
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

/-- The number of non-trivial shift-pair domains of size at most `w` over `N` rows
is bounded above by `(2 * N + 1) ^ w`. -/
theorem shift_pair_count_le (N w : ℕ) :
    ∑ i ∈ Finset.Icc 1 w, N.choose i * (2 ^ i - 1) ≤ (2 * N + 1) ^ w := by
  have hsub : Finset.Icc 1 w ⊆ Finset.range (w + 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  calc
    ∑ i ∈ Finset.Icc 1 w, N.choose i * (2 ^ i - 1)
      ≤ ∑ i ∈ Finset.Icc 1 w, (2 * N) ^ i * 1 ^ (w - i) * w.choose i := by
        apply Finset.sum_le_sum
        intro i hi
        have hiw : i ≤ w := (Finset.mem_Icc.mp hi).2
        have hch : N.choose i ≤ N ^ i := choose_le_pow_self N i
        have h2 : 2 ^ i - 1 ≤ 2 ^ i := Nat.sub_le _ _
        have hpos : 1 ≤ w.choose i := Nat.choose_pos hiw
        calc
          N.choose i * (2 ^ i - 1) ≤ N ^ i * 2 ^ i := Nat.mul_le_mul hch h2
          _ = (2 * N) ^ i := by rw [mul_pow, mul_comm]
          _ = (2 * N) ^ i * 1 ^ (w - i) * 1 := by simp
          _ ≤ (2 * N) ^ i * 1 ^ (w - i) * w.choose i := Nat.mul_le_mul_left _ hpos
    _ ≤ ∑ i ∈ Finset.range (w + 1), (2 * N) ^ i * 1 ^ (w - i) * w.choose i :=
        Finset.sum_le_sum_of_subset hsub
    _ = (2 * N + 1) ^ w := (add_pow (2 * N) 1 w).symm

/-- For `w ≥ 1`, the shift-pair domain count is strictly less than `(2 * N + 1) ^ w`. -/
theorem shift_pair_count_lt {N w : ℕ} (hw : 1 ≤ w) :
    ∑ i ∈ Finset.Icc 1 w, N.choose i * (2 ^ i - 1) < (2 * N + 1) ^ w := by
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 w) := by
    simp [Finset.disjoint_singleton_left]
  have hunion : {0} ∪ Finset.Icc 1 w = Finset.range (w + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
    omega
  have hterm :
      ∑ i ∈ Finset.Icc 1 w, N.choose i * (2 ^ i - 1)
        ≤ ∑ i ∈ Finset.Icc 1 w, (2 * N) ^ i * 1 ^ (w - i) * w.choose i := by
    apply Finset.sum_le_sum
    intro i hi
    have hiw : i ≤ w := (Finset.mem_Icc.mp hi).2
    calc
      N.choose i * (2 ^ i - 1) ≤ N ^ i * 2 ^ i :=
        Nat.mul_le_mul (choose_le_pow_self N i) (Nat.sub_le _ _)
      _ = (2 * N) ^ i := by rw [mul_pow, mul_comm]
      _ = (2 * N) ^ i * 1 ^ (w - i) * 1 := by simp
      _ ≤ (2 * N) ^ i * 1 ^ (w - i) * w.choose i :=
        Nat.mul_le_mul_left _ (Nat.choose_pos hiw)
  have hsum :
      1 + ∑ i ∈ Finset.Icc 1 w, (2 * N) ^ i * 1 ^ (w - i) * w.choose i
        = (2 * N + 1) ^ w := by
    rw [add_pow (2 * N) 1 w, ← hunion, Finset.sum_union hdisj]
    simp
  omega

/-- The number of column-domain subsets of size at most `w` over `N * L` columns
is bounded above by `(N * L + 1) ^ w`. -/
theorem col_domain_count_le (N L w : ℕ) :
    ∑ i ∈ Finset.range (w + 1), (N * L).choose i ≤ (N * L + 1) ^ w := by
  calc
    ∑ i ∈ Finset.range (w + 1), (N * L).choose i
      ≤ ∑ i ∈ Finset.range (w + 1), (N * L) ^ i * 1 ^ (w - i) * w.choose i := by
        apply Finset.sum_le_sum
        intro i hi
        have hiw : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          (N * L).choose i ≤ (N * L) ^ i := choose_le_pow_self (N * L) i
          _ = (N * L) ^ i * 1 ^ (w - i) * 1 := by simp
          _ ≤ (N * L) ^ i * 1 ^ (w - i) * w.choose i :=
            Nat.mul_le_mul_left _ (Nat.choose_pos hiw)
    _ = (N * L + 1) ^ w := (add_pow (N * L) 1 w).symm

/-! ### 2. Exact-Fiber Row & Shift Exception Budgets -/

/-- If `M ≥ w * (4 * N + 2) ^ w`, then the per-node shift exception measure is at most
`R * 2 ^ (-w)`. -/
theorem shift_measure_bound {R M : ℝ} {N w : ℕ}
    (hR : 0 ≤ R) (hM_pos : 0 < M)
    (hM : (w : ℝ) * (4 * (N : ℝ) + 2) ^ w ≤ M) :
    R * (2 * (N : ℝ) + 1) ^ w * ((w : ℝ) / M) ≤ R * (2 : ℝ) ^ (-(w : ℤ)) := by
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have h4N : (4 * (N : ℝ) + 2) ^ w = (2 : ℝ) ^ w * (2 * (N : ℝ) + 1) ^ w := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h4N] at hM
  have hfrac : (2 * (N : ℝ) + 1) ^ w * ((w : ℝ) / M) ≤ (2 : ℝ) ^ (-(w : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have hmul : (2 * (N : ℝ) + 1) ^ w * (w : ℝ) * (2 : ℝ) ^ w ≤ 1 * M := by
      linarith
    rw [mul_div_assoc', div_le_div_iff₀ hM_pos h2w_pos]
    exact hmul
  calc
    R * (2 * (N : ℝ) + 1) ^ w * ((w : ℝ) / M)
      = R * ((2 * (N : ℝ) + 1) ^ w * ((w : ℝ) / M)) := by ring
    _ ≤ R * (2 : ℝ) ^ (-(w : ℤ)) := mul_le_mul_of_nonneg_left hfrac hR

/-- Under `S * R ≤ 2 ^ (w - 3)` with `w ≥ 4`, the total row and shift exception measure
is at most `1 / 4`, leaving surviving measure at least `3 / 4`. -/
theorem row_total_exception_bound {S R : ℝ} {w : ℕ}
    (hw : 4 ≤ w) (hSR : S * R ≤ (2 : ℝ) ^ (w - 3)) :
    S * (R * (2 : ℝ) ^ (-(w : ℤ)) + R * (2 : ℝ) ^ (-(w : ℤ))) ≤ 1 / 4 ∧
      3 / 4 ≤ 1 - S * (R * (2 : ℝ) ^ (1 - (w : ℤ))) := by
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow_eq : (2 : ℝ) * (2 : ℝ) ^ (-(w : ℤ)) = (2 : ℝ) ^ (1 - (w : ℤ)) := by
    rw [show (1 - (w : ℤ)) = (1 : ℤ) + (-(w : ℤ)) by ring, zpow_add₀ h2_ne, zpow_one]
  have hprod : (2 : ℝ) ^ (w - 3) * (2 : ℝ) ^ (1 - (w : ℤ)) = 1 / 4 := by
    rw [← zpow_natCast, ← zpow_add₀ h2_ne]
    have hexp : ((w - 3 : ℕ) : ℤ) + (1 - (w : ℤ)) = -2 := by omega
    rw [hexp]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (w : ℤ)) := by positivity
  have hbound : S * (R * (2 : ℝ) ^ (1 - (w : ℤ))) ≤ 1 / 4 := by
    calc
      S * (R * (2 : ℝ) ^ (1 - (w : ℤ)))
        = (S * R) * (2 : ℝ) ^ (1 - (w : ℤ)) := by ring
      _ ≤ (2 : ℝ) ^ (w - 3) * (2 : ℝ) ^ (1 - (w : ℤ)) :=
          mul_le_mul_of_nonneg_right hSR (le_of_lt hpos)
      _ = 1 / 4 := hprod
  have hrew :
      S * (R * (2 : ℝ) ^ (-(w : ℤ)) + R * (2 : ℝ) ^ (-(w : ℤ)))
        = S * (R * (2 : ℝ) ^ (1 - (w : ℤ))) := by
    calc
      S * (R * (2 : ℝ) ^ (-(w : ℤ)) + R * (2 : ℝ) ^ (-(w : ℤ)))
        = S * (R * ((2 : ℝ) * (2 : ℝ) ^ (-(w : ℤ)))) := by ring
      _ = S * (R * (2 : ℝ) ^ (1 - (w : ℤ))) := by rw [hpow_eq]
  constructor
  · rw [hrew]
    exact hbound
  · linarith

/-- Conditioning on a surviving event of measure `μ ≥ 3 / 4` inflates `(L * M) ^ (-g)`
by at most a factor of `2 ^ g` for `g ≥ 1`. -/
theorem spread_over_empty_of_ge_three_quarters {μ L M : ℝ} {g : ℕ}
    (hμ : 3 / 4 ≤ μ) (hg : 1 ≤ g) (hLM : 1 ≤ L * M) :
    (1 / μ) * (L * M) ^ (-(g : ℤ)) ≤ (2 / (L * M)) ^ g := by
  have hμ_pos : 0 < μ := by linarith
  have hLM_pos : 0 < L * M := by linarith
  have h1 : 1 / μ ≤ 2 := by
    rw [div_le_iff₀ hμ_pos]
    linarith
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ g := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ g := pow_le_pow_right₀ (by norm_num) hg
  have hinv_pos : 0 ≤ (L * M) ^ (-(g : ℤ)) := by positivity
  calc
    (1 / μ) * (L * M) ^ (-(g : ℤ))
      ≤ (2 : ℝ) * (L * M) ^ (-(g : ℤ)) := mul_le_mul_of_nonneg_right h1 hinv_pos
    _ ≤ (2 : ℝ) ^ g * (L * M) ^ (-(g : ℤ)) := mul_le_mul_of_nonneg_right h2 hinv_pos
    _ = (2 / (L * M)) ^ g := by
      rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-! ### 3. Exact-Fiber Dense-Column Exception Budget -/

/-- With threshold `θ = (4 * N * L + 4) ^ (-w)`, the per-node column exception budget
simplifies identically to `4 ^ (-w)`. -/
theorem col_per_node_bound (N L w : ℕ) :
    ((N * L + 1 : ℝ)) ^ w * (4 * (N * L : ℝ) + 4) ^ (-(w : ℤ)) = (4 : ℝ) ^ (-(w : ℤ)) := by
  have hNL_pos : (0 : ℝ) < (N * L + 1 : ℝ) := by positivity
  have hNL_ne : (N * L + 1 : ℝ) ≠ 0 := ne_of_gt hNL_pos
  have h4_ne : (4 : ℝ) ≠ 0 := by norm_num
  have hfac : 4 * (N * L : ℝ) + 4 = 4 * (N * L + 1 : ℝ) := by ring
  rw [hfac, mul_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hpow_ne : ((N * L + 1 : ℝ)) ^ w ≠ 0 := pow_ne_zero w hNL_ne
  field_simp [hpow_ne, h4_ne]

/-- Under `S * R ≤ 2 ^ (w - 3)`, the union bound over all nodes and exact fibers gives
column exception measure at most `2 ^ (-w - 3)`. -/
theorem col_total_exception_bound {S R : ℝ} {w : ℕ}
    (hw : 4 ≤ w) (hSR : S * R ≤ (2 : ℝ) ^ (w - 3)) :
    S * R * (4 : ℝ) ^ (-(w : ℤ)) ≤ (2 : ℝ) ^ (-(w : ℤ) - 3) ∧
      1 - (2 : ℝ) ^ (-(w : ℤ) - 3) ≤ 1 - S * R * (4 : ℝ) ^ (-(w : ℤ)) := by
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (-(w : ℤ)) := by positivity
  have h4eq : (4 : ℝ) ^ (-(w : ℤ)) = (2 : ℝ) ^ (-2 * (w : ℤ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
    congr 1
    ring
  have hprod : (2 : ℝ) ^ (w - 3) * (4 : ℝ) ^ (-(w : ℤ)) = (2 : ℝ) ^ (-(w : ℤ) - 3) := by
    rw [h4eq, ← zpow_natCast, ← zpow_add₀ h2_ne]
    congr 1
    omega
  have hbound : S * R * (4 : ℝ) ^ (-(w : ℤ)) ≤ (2 : ℝ) ^ (-(w : ℤ) - 3) := by
    calc
      S * R * (4 : ℝ) ^ (-(w : ℤ))
        ≤ (2 : ℝ) ^ (w - 3) * (4 : ℝ) ^ (-(w : ℤ)) :=
          mul_le_mul_of_nonneg_right hSR h4pos
      _ = (2 : ℝ) ^ (-(w : ℤ) - 3) := hprod
  exact ⟨hbound, by linarith⟩

/-- For `w ≥ 4` and `N, L ≥ 1`, the dense-column threshold `(4 * N * L + 4) ^ (-w)`
is strictly smaller than the surviving measure `1 - 2 ^ (-w - 3)`. -/
theorem col_surviving_gt_theta {N L w : ℕ}
    (hw : 4 ≤ w) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (4 * (N * L : ℝ) + 4) ^ (-(w : ℤ)) < 1 - (2 : ℝ) ^ (-(w : ℤ) - 3) := by
  have hNL : (1 : ℝ) ≤ (N * L : ℝ) := by
    have : 1 ≤ N * L := Nat.mul_pos hN hL
    exact_mod_cast this
  have hbase : (8 : ℝ) ≤ 4 * (N * L : ℝ) + 4 := by linarith
  have htheta : (4 * (N * L : ℝ) + 4) ^ (-(w : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have hpow : (2 : ℝ) ≤ (4 * (N * L : ℝ) + 4) ^ w := by
      calc
        (2 : ℝ) ≤ (8 : ℝ) ^ 4 := by norm_num
        _ ≤ (8 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw
        _ ≤ (4 * (N * L : ℝ) + 4) ^ w := pow_le_pow_left₀ (by norm_num) hbase w
    have hpos : (0 : ℝ) < (4 * (N * L : ℝ) + 4) ^ w := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have herr : (2 : ℝ) ^ (-(w : ℤ) - 3) < 1 / 2 := by
    have hrew : (-(w : ℤ) - 3) = -((w + 3 : ℕ) : ℤ) := by omega
    rw [hrew, zpow_neg, zpow_natCast, inv_eq_one_div]
    have hpow : (2 : ℝ) < (2 : ℝ) ^ (w + 3) := by
      calc
        (2 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
        _ ≤ (2 : ℝ) ^ (w + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (w + 3) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

/-! ### 4. Generalized Fan-in `F` Spread Parameter Bound -/

/-- Under the generalized fan-in `F` parameter regime
`L ≥ 11 * F * n * w ^ 2 * log (4 * N * L + 4)`, we have
`(L / (4 * F * n * w)) / exp 1 ≥ w * log (4 * N * L + 4)`. -/
theorem spread_exp_condition {F n w N : ℕ} {L : ℝ}
    (hF : 2 ≤ F) (hn : 1 ≤ n) (hw : 4 ≤ w) (hN : 1 ≤ N) (hL_pos : 0 < L)
    (hL : 11 * (F : ℝ) * (n : ℝ) * (w : ℝ) ^ 2 * Real.log (4 * (N : ℝ) * L + 4) ≤ L) :
    (L / (4 * (F : ℝ) * (n : ℝ) * (w : ℝ))) / Real.exp 1 ≥
      (w : ℝ) * Real.log (4 * (N : ℝ) * L + 4) := by
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hden_pos : (0 : ℝ) < 4 * (F : ℝ) * (n : ℝ) * (w : ℝ) := by positivity
  have harg_ge : (1 : ℝ) ≤ 4 * (N : ℝ) * L + 4 := by
    have : 0 < 4 * (N : ℝ) * L := by positivity
    linarith
  have hlog_nonneg : 0 ≤ Real.log (4 * (N : ℝ) * L + 4) := Real.log_nonneg harg_ge
  have hexp_lt : Real.exp 1 < 11 / 4 := by
    linarith [Real.exp_one_lt_d9]
  have h4exp : 4 * Real.exp 1 ≤ 11 := by linarith
  have hfac_nonneg :
      0 ≤ (F : ℝ) * (n : ℝ) * (w : ℝ) ^ 2 * Real.log (4 * (N : ℝ) * L + 4) := by
    positivity
  have hmul :
      (w : ℝ) * Real.log (4 * (N : ℝ) * L + 4) *
          (4 * (F : ℝ) * (n : ℝ) * (w : ℝ) * Real.exp 1) ≤ L := by
    calc
      (w : ℝ) * Real.log (4 * (N : ℝ) * L + 4) *
          (4 * (F : ℝ) * (n : ℝ) * (w : ℝ) * Real.exp 1)
        = (4 * Real.exp 1) *
            ((F : ℝ) * (n : ℝ) * (w : ℝ) ^ 2 * Real.log (4 * (N : ℝ) * L + 4)) := by ring
      _ ≤ 11 * ((F : ℝ) * (n : ℝ) * (w : ℝ) ^ 2 * Real.log (4 * (N : ℝ) * L + 4)) :=
          mul_le_mul_of_nonneg_right h4exp hfac_nonneg
      _ = 11 * (F : ℝ) * (n : ℝ) * (w : ℝ) ^ 2 * Real.log (4 * (N : ℝ) * L + 4) := by ring
      _ ≤ L := hL
  rw [ge_iff_le, div_div, le_div_iff₀ (mul_pos hden_pos hexp_pos)]
  exact hmul

/-! ### 5. Exact Alice-Side Linear-Sum Cardinality Bound -/

/-- Alice-side partial linear sum on Boolean inputs `x : Fin v → Bool`. -/
def aliceSum {v : ℕ} (a : Fin v → ℤ) (x : Fin v → Bool) : ℤ :=
  ∑ i : Fin v, if x i then a i else 0

/-- Sum of positive parts of coefficients `a`. -/
def posPartSum {v : ℕ} (a : Fin v → ℤ) : ℤ :=
  ∑ i : Fin v, max (a i) 0

/-- Sum of negative parts of coefficients `a`. -/
def negPartSum {v : ℕ} (a : Fin v → ℤ) : ℤ :=
  ∑ i : Fin v, max (-a i) 0

/-- Every Alice-side linear sum lies in `[-A_-, A_+]` with `A_+ + A_- ≤ v * W_max`. -/
theorem alice_linear_sum_range {v W : ℕ} (a : Fin v → ℤ)
    (ha : ∀ i, |a i| ≤ (W : ℤ)) (x : Fin v → Bool) :
    -negPartSum a ≤ aliceSum a x ∧
      aliceSum a x ≤ posPartSum a ∧
      posPartSum a + negPartSum a ≤ (v : ℤ) * (W : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold negPartSum aliceSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · unfold posPartSum aliceSum
    apply Finset.sum_le_sum
    intro i _
    cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · unfold posPartSum negPartSum
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin v, (max (a i) 0 + max (-a i) 0)
        ≤ ∑ _i : Fin v, (W : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := ha i
          have habs : max (a i) 0 + max (-a i) 0 = |a i| := by
            rcases le_total (a i) 0 with h | h
            · rw [max_eq_right h, max_eq_left (by omega), abs_of_nonpos h]; omega
            · rw [max_eq_left h, max_eq_right (by omega), abs_of_nonneg h]; omega
          linarith
      _ = (v : ℤ) * (W : ℤ) := by simp

/-- The image of a single Alice-side linear form of max weight `W` over `v` Boolean
variables has cardinality at most `v * W + 1`. -/
theorem alice_linear_sum_card_le {v W : ℕ} (a : Fin v → ℤ)
    (ha : ∀ i, |a i| ≤ (W : ℤ)) :
    ((Finset.univ : Finset (Fin v → Bool)).image (aliceSum a)).card ≤ v * W + 1 := by
  have hsub :
      (Finset.univ : Finset (Fin v → Bool)).image (aliceSum a) ⊆
        Finset.Icc (-negPartSum a) (posPartSum a) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    have hrange := alice_linear_sum_range a ha x
    exact Finset.mem_Icc.mpr ⟨hrange.1, hrange.2.1⟩
  have hbound : posPartSum a + negPartSum a ≤ (v : ℤ) * (W : ℤ) :=
    (alice_linear_sum_range a ha (fun _ => false)).2.2
  calc
    ((Finset.univ : Finset (Fin v → Bool)).image (aliceSum a)).card
      ≤ (Finset.Icc (-negPartSum a) (posPartSum a)).card := Finset.card_le_card hsub
    _ = (posPartSum a + 1 - -negPartSum a).toNat := Int.card_Icc _ _
    _ ≤ v * W + 1 := by omega

/-- For `d` linear forms of max weight `W` over `v` Boolean variables, the image of the
`d`-tuple of Alice sums in `Fin d → ℤ` has cardinality at most `(v * W + 1) ^ d`. -/
theorem rd_cp_star_tuple_card_le {d v W : ℕ} (a : Fin d → Fin v → ℤ)
    (ha : ∀ j i, |a j i| ≤ (W : ℤ)) :
    ((Finset.univ : Finset (Fin v → Bool)).image (fun x j => aliceSum (a j) x)).card ≤
      (v * W + 1) ^ d := by
  let S : Fin d → Finset ℤ := fun j =>
    (Finset.univ : Finset (Fin v → Bool)).image (aliceSum (a j))
  have hsub :
      (Finset.univ : Finset (Fin v → Bool)).image (fun x j => aliceSum (a j) x) ⊆
        Fintype.piFinset S := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  calc
    ((Finset.univ : Finset (Fin v → Bool)).image (fun x j => aliceSum (a j) x)).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _j : Fin d, (v * W + 1) :=
      Finset.prod_le_prod (fun j _ => alice_linear_sum_card_le (a j) (ha j))
    _ = (v * W + 1) ^ d := by simp

/-! ### 6. Simultaneous Tradeoff & Regime Corollaries -/

/-- From the exact-fiber DAG lower bound `S * R > 2 ^ (w - 3)` and the Alice-tuple
cardinality bound `R ≤ (v * W + 1) ^ d`, derive `S > 2 ^ (w - 3) / (v * W + 1) ^ d`. -/
theorem rd_cp_star_lower_bound {S R : ℝ} {v W d w : ℕ}
    (hSR : (2 : ℝ) ^ (w - 3) < S * R) (hR_pos : 0 < R)
    (hR : R ≤ ((v * W + 1 : ℕ) : ℝ) ^ d) :
    (2 : ℝ) ^ (w - 3) / ((v * W + 1 : ℕ) : ℝ) ^ d < S := by
  have hden_pos : (0 : ℝ) < ((v * W + 1 : ℕ) : ℝ) ^ d := by positivity
  have hnum_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (w - 3) := by positivity
  calc
    (2 : ℝ) ^ (w - 3) / ((v * W + 1 : ℕ) : ℝ) ^ d
      ≤ (2 : ℝ) ^ (w - 3) / R := div_le_div_of_nonneg_left hnum_pos hR_pos hR
    _ < S := (div_lt_iff₀ hR_pos).mpr hSR

/-- Simultaneous size-weight-width exponential tradeoff: if
`d * log_2(v * W + 1) ≤ (1 - ε) * w`, then `2 ^ (w - 3) / (v * W + 1) ^ d ≥ 2 ^ (ε * w - 3)`. -/
theorem simultaneous_tradeoff_exp {v W d w : ℕ} {ε : ℝ}
    (hw : 3 ≤ w)
    (hlog : (d : ℝ) * Real.logb 2 ((v * W + 1 : ℕ) : ℝ) ≤ (1 - ε) * (w : ℝ)) :
    (2 : ℝ) ^ (ε * (w : ℝ) - 3) ≤
      (2 : ℝ) ^ (w - 3) / ((v * W + 1 : ℕ) : ℝ) ^ d := by
  have hbase_pos : (0 : ℝ) < ((v * W + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((v * W + 1 : ℕ) : ℝ) ^ d := by positivity
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hden_eq :
      ((v * W + 1 : ℕ) : ℝ) ^ d =
        (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 ((v * W + 1 : ℕ) : ℝ)) := by
    rw [mul_comm (d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hbase_pos, Real.rpow_natCast]
  have hden_le : ((v * W + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ ((1 - ε) * (w : ℝ)) := by
    rw [hden_eq]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt h2_gt) hlog
  have hnum_eq : (2 : ℝ) ^ (w - 3) = (2 : ℝ) ^ ((w : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hw]
    norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - ε) * (w : ℝ)) := by positivity
  calc
    (2 : ℝ) ^ (ε * (w : ℝ) - 3)
      = (2 : ℝ) ^ (((w : ℝ) - 3) - (1 - ε) * (w : ℝ)) := by
        congr 1; ring
    _ = (2 : ℝ) ^ ((w : ℝ) - 3) / (2 : ℝ) ^ ((1 - ε) * (w : ℝ)) :=
        Real.rpow_sub (by norm_num) _ _
    _ = (2 : ℝ) ^ (w - 3) / (2 : ℝ) ^ ((1 - ε) * (w : ℝ)) := by rw [hnum_eq]
    _ ≤ (2 : ℝ) ^ (w - 3) / ((v * W + 1 : ℕ) : ℝ) ^ d :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Poset monotone circuit size lower bound: if `(C + m) * R > 2 ^ (w - 3)` and
`R ≤ 2 ^ (w / 2)` with `w ≥ 8`, then `C > 2 ^ (w / 2 - 3) - m`. -/
theorem poset_monotone_circuit_lb {C m R : ℝ} {w : ℕ}
    (hw : 8 ≤ w) (hCR : (2 : ℝ) ^ (w - 3) < (C + m) * R)
    (hR_pos : 0 < R) (hR : R ≤ (2 : ℝ) ^ ((w : ℝ) / 2)) :
    (2 : ℝ) ^ ((w : ℝ) / 2 - 3) - m < C := by
  have hnum_eq : (2 : ℝ) ^ (w - 3) = (2 : ℝ) ^ ((w : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ w)]
    norm_num
  have hstep : (2 : ℝ) ^ ((w : ℝ) / 2 - 3) < C + m := by
    calc
      (2 : ℝ) ^ ((w : ℝ) / 2 - 3)
        = (2 : ℝ) ^ (((w : ℝ) - 3) - (w : ℝ) / 2) := by
          congr 1; ring
      _ = (2 : ℝ) ^ ((w : ℝ) - 3) / (2 : ℝ) ^ ((w : ℝ) / 2) :=
          Real.rpow_sub (by norm_num) _ _
      _ = (2 : ℝ) ^ (w - 3) / (2 : ℝ) ^ ((w : ℝ) / 2) := by rw [hnum_eq]
      _ ≤ (2 : ℝ) ^ (w - 3) / R :=
          div_le_div_of_nonneg_left (by positivity) hR_pos hR
      _ < C + m := (div_lt_iff₀ hR_pos).mpr hCR
  linarith

/-! ### 7. Abstract Exact-Fiber Product Rectangle Membership -/

/-- Exact-fiber membership: fixing Alice's summary `a x = r` and restricting Bob to
`(r, b y) ∈ E` guarantees `(a x, b y) ∈ E`. -/
theorem exact_fiber_membership {α β ρ : Type*}
    (a : α → ρ) (b : β → ρ) (E : Set (ρ × ρ)) (r : ρ) (x : α) (y : β)
    (hx : a x = r) (hy : (r, b y) ∈ E) :
    (a x, b y) ∈ E := by
  rwa [hx]

/-- Exact-fiber product rectangle `X' ×ˢ Y'` is contained in the relation
`{(x, y) | (a x, b y) ∈ E}`. -/
theorem exact_fiber_rectangle_subset {α β ρ : Type*}
    (a : α → ρ) (b : β → ρ) (E : Set (ρ × ρ)) (r : ρ) :
    {x : α | a x = r} ×ˢ {y : β | (r, b y) ∈ E} ⊆
      {p : α × β | (a p.1, b p.2) ∈ E} := by
  intro p hp
  exact exact_fiber_membership a b E r p.1 p.2 hp.1 hp.2

end CuttingPlanesRdSeparation
