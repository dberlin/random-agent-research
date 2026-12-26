module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section

namespace SigmaKSat

/-!
# Time-Space Lower Bounds for $\Sigma_k$-SAT

Formalization of:
1. All-$k$ quintic vs. classical Buss--Williams cubic comparison (`quintic_neg_at_classical_root`).
2. Stall quadratic analysis (`stall_quadratic_pos_of_quintic_neg`).
3. Batching side-condition margin (`batching_margin_all_k`).
4. Formal deduction system (`Reachable`) with certified rational lower bounds for Theorem 1
   and certified finite-round regrouping refutations for Theorem 2 at $k = 2, 3, 4, 5$.
-/

/-! ## Section 1: All-$k$ Quintic vs. Classical Cubic Comparison -/

/-- The classical Buss--Williams cubic polynomial $C_k(x) = x^3 - k x^2 - 2k x + k^2$. -/
def C_poly (k : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 - (k : ℝ) * x ^ 2 - 2 * (k : ℝ) * x + (k : ℝ) ^ 2

/-- The improved quintic polynomial
$P_k(x) = x^5 - (k+1) x^4 - k x^3 + k(k+1) x^2 + k^2 x - k^3$. -/
def P_poly (k : ℕ) (x : ℝ) : ℝ :=
  x ^ 5 - ((k : ℝ) + 1) * x ^ 4 - (k : ℝ) * x ^ 3
    + (k : ℝ) * ((k : ℝ) + 1) * x ^ 2 + (k : ℝ) ^ 2 * x - (k : ℝ) ^ 3

/-- Exact factored identity for $C_k(x)$. -/
theorem C_poly_eq (k : ℕ) (x : ℝ) :
    C_poly k x = (x - (k : ℝ)) * (x ^ 2 - (k : ℝ)) - (k : ℝ) * x := by
  unfold C_poly
  ring

/-- Exact factored identity for $P_k(x)$. -/
theorem P_poly_eq (k : ℕ) (x : ℝ) :
    P_poly k x = x ^ 2 * (x - (k : ℝ) - 1) * (x ^ 2 - (k : ℝ)) + (k : ℝ) ^ 2 * (x - (k : ℝ)) := by
  unfold P_poly
  ring

/-- Exact polynomial remainder identity relating $P_k(x)$ and $C_k(x)$. -/
theorem P_poly_mod_C_poly (k : ℕ) (x : ℝ) :
    P_poly k x = (x ^ 2 - x) * C_poly k x - (k : ℝ) * (x - (k : ℝ)) ^ 2 := by
  unfold P_poly C_poly
  ring

/-- At the upper endpoint $x = k + 1$, $P_k(k+1) = k^2$. -/
theorem P_poly_at_succ (k : ℕ) :
    P_poly k ((k : ℝ) + 1) = (k : ℝ) ^ 2 := by
  unfold P_poly
  ring

/-- For every $k \ge 2$ and every classical Buss--Williams root $x \in (k, k+1)$ with $C_k(x) = 0$:
1. $P_k(x) = -k^2 x (x - k) / (x^2 - k)$,
2. $P_k(x) < 0$,
3. $P_k(k + 1) = k^2 > 0$,
4. By the Intermediate Value Theorem, there exists a root $c_1^{(k)} \in (x, k+1)$ of $P_k$,
   strictly beating the classical root $x$. -/
theorem quintic_neg_at_classical_root (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx_lo : (k : ℝ) < x) (hx_hi : x < (k : ℝ) + 1) (hC : C_poly k x = 0) :
    P_poly k x = -(k : ℝ) ^ 2 * x * (x - (k : ℝ)) / (x ^ 2 - (k : ℝ)) ∧
    P_poly k x < 0 ∧
    0 < P_poly k ((k : ℝ) + 1) ∧
    ∃ c₁ : ℝ, x < c₁ ∧ c₁ < (k : ℝ) + 1 ∧ P_poly k c₁ = 0 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hxk_pos : 0 < x - (k : ℝ) := by linarith
  have hx2k_pos : 0 < x ^ 2 - (k : ℝ) := by nlinarith
  have hP_sq : P_poly k x = -(k : ℝ) * (x - (k : ℝ)) ^ 2 := by
    rw [P_poly_mod_C_poly, hC]
    ring
  have hC_rel : (x - (k : ℝ)) * (x ^ 2 - (k : ℝ)) = (k : ℝ) * x := by
    have h := C_poly_eq k x
    linarith
  have hP_eq : P_poly k x = -(k : ℝ) ^ 2 * x * (x - (k : ℝ)) / (x ^ 2 - (k : ℝ)) := by
    rw [hP_sq, eq_div_iff (ne_of_gt hx2k_pos)]
    calc
      -(k : ℝ) * (x - (k : ℝ)) ^ 2 * (x ^ 2 - (k : ℝ))
          = -(k : ℝ) * (x - (k : ℝ)) * ((x - (k : ℝ)) * (x ^ 2 - (k : ℝ))) := by ring
      _ = -(k : ℝ) * (x - (k : ℝ)) * ((k : ℝ) * x) := by rw [hC_rel]
      _ = -(k : ℝ) ^ 2 * x * (x - (k : ℝ)) := by ring
  have hP_neg : P_poly k x < 0 := by
    rw [hP_sq]
    nlinarith [sq_pos_of_pos hxk_pos]
  have hP_pos : 0 < P_poly k ((k : ℝ) + 1) := by
    rw [P_poly_at_succ]
    positivity
  have hcont : Continuous (P_poly k) := by
    unfold P_poly
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (P_poly k x) (P_poly k ((k : ℝ) + 1)) := ⟨hP_neg, hP_pos⟩
  obtain ⟨c₁, hc₁_mem, hc₁_root⟩ :=
    intermediate_value_Ioo (le_of_lt hx_hi) hcont.continuousOn hmem
  exact ⟨hP_eq, hP_neg, hP_pos, ⟨c₁, hc₁_mem.1, hc₁_mem.2, hc₁_root⟩⟩

/-! ## Section 2: Stall Quadratic Analysis -/

/-- The stall quadratic $p_{\mathrm{stall}}(k, c, \gamma) = k\gamma^2 - (c-1)(c/k+1)\gamma + (c-1)c/k$. -/
noncomputable def p_stall (k : ℕ) (c γ : ℝ) : ℝ :=
  (k : ℝ) * γ ^ 2 - (c - 1) * (c / (k : ℝ) + 1) * γ + (c - 1) * c / (k : ℝ)

/-- The vertex $\gamma_{\min} = \frac{(c-1)(c/k+1)}{2k}$ of the stall quadratic. -/
noncomputable def gamma_min (k : ℕ) (c : ℝ) : ℝ :=
  (c - 1) * (c / (k : ℝ) + 1) / (2 * (k : ℝ))

/-- Exact right-endpoint identity:
$k^2 c^2 p_{\mathrm{stall}}(k, c, c/k - 1/c) = -P_k(c)$. -/
theorem p_stall_right_endpoint (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : c ≠ 0) :
    (k : ℝ) ^ 2 * c ^ 2 * p_stall k c (c / (k : ℝ) - 1 / c) = -P_poly k c := by
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  unfold p_stall P_poly
  field_simp [hk_ne, hc]
  ring

/-- The vertex $\gamma_{\min}$ lies strictly to the right of the right endpoint $c/k - 1/c$
whenever $k \ge 2$, $c > k$, and $c > (1 + \sqrt{17})/2$. -/
theorem gamma_min_gt_right_endpoint (k : ℕ) (hk : 2 ≤ k) (c : ℝ)
    (hc_lo : (k : ℝ) < c) (hc_sqrt : (1 + Real.sqrt 17) / 2 < c) :
    c / (k : ℝ) - 1 / c < gamma_min k c := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  have hdiff :
      gamma_min k c - (c / (k : ℝ) - 1 / c) =
        (c - (k : ℝ)) * (c ^ 2 - c - 2 * (k : ℝ)) / (2 * (k : ℝ) ^ 2 * c) := by
    unfold gamma_min
    field_simp [ne_of_gt hk_pos, ne_of_gt hc_pos]
    ring
  have hquad : 0 < c ^ 2 - c - 2 * (k : ℝ) := by
    by_cases hk2 : k = 2
    · subst hk2
      have h1 : Real.sqrt 17 < 2 * c - 1 := by linarith
      have h2 : (Real.sqrt 17) ^ 2 < (2 * c - 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg 17]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)] at h2
      push_cast
      linarith
    · have hk3 : 3 ≤ k := by omega
      have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hfac : c ^ 2 - c - 2 * (k : ℝ) =
          (c - (k : ℝ)) * (c + (k : ℝ) - 1) + (k : ℝ) * ((k : ℝ) - 3) := by ring
      nlinarith
  have hnum : 0 < (c - (k : ℝ)) * (c ^ 2 - c - 2 * (k : ℝ)) := by nlinarith
  have hden : 0 < 2 * (k : ℝ) ^ 2 * c := by positivity
  have hpos : 0 < gamma_min k c - (c / (k : ℝ) - 1 / c) := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

/-- On $(-\infty, \gamma_{\min}]$, the stall quadratic $p_{\mathrm{stall}}(k, c, \gamma)$ is
strictly decreasing. -/
theorem p_stall_strictAntiOn (k : ℕ) (hk : 2 ≤ k) (c : ℝ) :
    StrictAntiOn (p_stall k c) (Set.Iic (gamma_min k c)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1 : γ₁ ≤ gamma_min k c := hγ₁
  have h2 : γ₂ ≤ gamma_min k c := hγ₂
  have hdiff :
      p_stall k c γ₁ - p_stall k c γ₂ =
        (k : ℝ) * (γ₂ - γ₁) * (2 * gamma_min k c - γ₁ - γ₂) := by
    unfold p_stall gamma_min
    field_simp [ne_of_gt hk_pos]
    ring
  have hpos : 0 < p_stall k c γ₁ - p_stall k c γ₂ := by
    rw [hdiff]
    have hsum : 0 < 2 * gamma_min k c - γ₁ - γ₂ := by linarith
    have hgap : 0 < γ₂ - γ₁ := by linarith
    positivity
  linarith

/-- If $P_k(c) < 0$ for $k \ge 2$, $c \in (k, k+1)$ with $c > (1 + \sqrt{17})/2$, then
$p_{\mathrm{stall}}(k, c, \gamma) > 0$ for every $\gamma \in [1, c/k - 1/c]$. -/
theorem stall_quadratic_pos_of_quintic_neg (k : ℕ) (hk : 2 ≤ k) (c : ℝ)
    (hc_lo : (k : ℝ) < c) (_hc_hi : c < (k : ℝ) + 1)
    (hc_sqrt : (1 + Real.sqrt 17) / 2 < c) (hP : P_poly k c < 0)
    (γ : ℝ) (_hγ_lo : 1 ≤ γ) (hγ_hi : γ ≤ c / (k : ℝ) - 1 / c) :
    0 < p_stall k c γ := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  have hend_eq := p_stall_right_endpoint k hk c (ne_of_gt hc_pos)
  have hend_pos : 0 < p_stall k c (c / (k : ℝ) - 1 / c) := by
    have hprod_pos : 0 < (k : ℝ) ^ 2 * c ^ 2 * p_stall k c (c / (k : ℝ) - 1 / c) := by
      linarith
    have hkc_pos : 0 < (k : ℝ) ^ 2 * c ^ 2 := by positivity
    nlinarith
  have hv := gamma_min_gt_right_endpoint k hk c hc_lo hc_sqrt
  rcases eq_or_lt_of_le hγ_hi with rfl | hlt
  · exact hend_pos
  · have hanti := p_stall_strictAntiOn k hk c
      (show γ ≤ gamma_min k c by linarith)
      (show c / (k : ℝ) - 1 / c ≤ gamma_min k c by linarith) hlt
    linarith

/-! ## Section 3: Batching Side-Condition Margin -/

/-- For all $k \ge 2$, $c \in (k, k+1)$, and $\gamma \in [1, c/k - 1/c]$, setting
$\mu = c/k - \gamma$, $\beta = \mu / \gamma$, and
$w = ((c-1)\gamma + (c-1)\beta(\gamma-1)) / k$,
the batching side condition $w > c\beta(\gamma - 1)$ holds strictly. -/
theorem batching_margin_all_k (k : ℕ) (hk : 2 ≤ k) (c γ : ℝ)
    (hc_lo : (k : ℝ) < c) (hc_hi : c < (k : ℝ) + 1)
    (hγ_lo : 1 ≤ γ) (hγ_hi : γ ≤ c / (k : ℝ) - 1 / c) :
    let μ := c / (k : ℝ) - γ
    let β := μ / γ
    let w := ((c - 1) * γ + (c - 1) * β * (γ - 1)) / (k : ℝ)
    c * β * (γ - 1) < w := by
  intro μ β w
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  have hγ_pos : (0 : ℝ) < γ := by linarith
  have hck_lt : c / (k : ℝ) < 1 + 1 / (k : ℝ) := by
    rw [div_lt_iff₀ hk_pos]
    have : (1 + 1 / (k : ℝ)) * (k : ℝ) = (k : ℝ) + 1 := by
      field_simp [ne_of_gt hk_pos]
    linarith
  have hinv_c_pos : (0 : ℝ) < 1 / c := by positivity
  have hγ_sub_nn : 0 ≤ γ - 1 := by linarith
  have hγ_sub_lt : γ - 1 < 1 / (k : ℝ) := by linarith
  have hμ_pos : 0 < μ := by
    change 0 < c / (k : ℝ) - γ
    linarith
  have hμ_lt : μ < 1 / (k : ℝ) := by
    change c / (k : ℝ) - γ < 1 / (k : ℝ)
    linarith
  have hprod_lt : μ * (γ - 1) < 1 / (k : ℝ) ^ 2 := by
    have h1 : μ * (γ - 1) ≤ μ * (1 / (k : ℝ)) := by
      nlinarith
    have h2 : μ * (1 / (k : ℝ)) < (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
      have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      nlinarith
    have h3 : (1 / (k : ℝ)) * (1 / (k : ℝ)) = 1 / (k : ℝ) ^ 2 := by ring
    linarith
  have hcoeff_pos : 0 < ((k : ℝ) - 1) * c + 1 := by nlinarith
  have hcoeff_lt : ((k : ℝ) - 1) * c + 1 < (k : ℝ) ^ 2 := by nlinarith
  have hterm_lt : (((k : ℝ) - 1) * c + 1) * (μ * (γ - 1)) < 1 := by
    have h1 : (((k : ℝ) - 1) * c + 1) * (μ * (γ - 1)) <
        (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) := by
      have hμg_nn : 0 ≤ μ * (γ - 1) := by positivity
      nlinarith
    have h2 : (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = 1 := by
      field_simp [ne_of_gt hk_pos]
    linarith
  have hlhs_gt : 1 < (c - 1) * γ ^ 2 := by
    have h1 : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
    nlinarith
  have hscaled :
      (k : ℝ) * γ * (w - c * β * (γ - 1)) =
        (c - 1) * γ ^ 2 - (((k : ℝ) - 1) * c + 1) * (μ * (γ - 1)) := by
    dsimp only [w, β]
    field_simp [ne_of_gt hk_pos, ne_of_gt hγ_pos]
    ring
  have hpos : 0 < (k : ℝ) * γ * (w - c * β * (γ - 1)) := by
    rw [hscaled]
    linarith
  have hkγ_pos : 0 < (k : ℝ) * γ := by positivity
  nlinarith

/-! ## Section 4a: Theorem 1 Certified Rational Lower Bounds -/

theorem theorem1_cert_k2 : P_poly 2 (2934337 / 1000000) < 0 := by
  unfold P_poly
  norm_num

theorem theorem1_cert_k3 : P_poly 3 (3956541 / 1000000) < 0 := by
  unfold P_poly
  norm_num

theorem theorem1_cert_k4 : P_poly 4 (4969649 / 1000000) < 0 := by
  unfold P_poly
  norm_num

theorem theorem1_cert_k5 : P_poly 5 (5977742 / 1000000) < 0 := by
  unfold P_poly
  norm_num

/-! ## Section 4b: Formal Deduction System (`sigma_k_rule_system`) & Theorem 2 Certifications -/

/-- The abstract $\Sigma_k$-SAT alternation-trading deduction system over $\mathbb{Q}$.
A reachable state $(\gamma, \mu, \beta)$ represents the proved complexity-theoretic invariants;
reaching any state with $c \cdot \mu < 1$ yields a contradiction. -/
inductive Reachable (k : ℕ) (c : ℚ) : ℚ → ℚ → ℚ → Prop where
  /-- Base state $(\gamma_0, \mu_0, \beta_0) = (1, 1/k, 1/k)$. -/
  | base : Reachable k c 1 (1 / (k : ℚ)) (1 / (k : ℚ))
  /-- Monotonicity (weakening): decreasing $\gamma$ (while preserving $1 \le \gamma'$),
  increasing $\mu$, or increasing $\beta$ yields a weaker valid state. -/
  | weaken {γ μ β γ' μ' β' : ℚ} :
      Reachable k c γ μ β → 1 ≤ γ' → γ' ≤ γ → μ ≤ μ' → β ≤ β' → Reachable k c γ' μ' β'
  /-- Rule 1 (`Speedup`, Lemma 1): from $(\gamma, \mu, \beta)$ with $\gamma > 0, \mu > 0$,
  transition to $(\gamma, (c/k)\mu / (\mu + \gamma), \beta)$. -/
  | speedup {γ μ β : ℚ} :
      Reachable k c γ μ β → 0 < γ → 0 < μ →
      Reachable k c γ ((c / (k : ℚ)) * μ / (μ + γ)) β
  /-- Rule 2 (`Batching`, Lemma 2): from $(\gamma, \mu, \beta)$ with $\gamma > 0$,
  transition to $(\gamma, \mu, \mu / \gamma)$. -/
  | batching {γ μ β : ℚ} :
      Reachable k c γ μ β → 0 < γ →
      Reachable k c γ μ (μ / γ)
  /-- Rule 3 (`DualComp`, Proposition 1): from $(\gamma, \mu, \beta)$ and $\eta > 1$ satisfying
  the dual-composition and batching side conditions, transition to $(\eta, \mu, \beta)$. -/
  | dualComp {γ μ β : ℚ} (η : ℚ) :
      Reachable k c γ μ β →
      1 < η →
      ((c - 1) * η + (c - 1) * β * (η - 1)) / (k : ℚ) ≤ γ →
      c * β * (η - 1) ≤ ((c - 1) * η + (c - 1) * β * (η - 1)) / (k : ℚ) →
      Reachable k c η μ β
  /-- Rule 4 (`Regroup`, Lemma Inner + Lemma Down + Prop Regroup): from $(\gamma, \mu, \beta)$
  with $0 < \gamma < c/k$ and $\eta_0 > c/k$ satisfying the strict contraction condition,
  the $R_0 \ge \beta(\eta_0 - 1)$ side condition, and the $\gamma z \ge c\beta(\eta_0 - 1)$
  batching condition, transition to $(\gamma, \mu, (c/k)\mu / (\eta_0 \gamma))$. -/
  | regroup {γ μ β : ℚ} (η₀ : ℚ) :
      Reachable k c γ μ β →
      0 < γ →
      γ < c / (k : ℚ) →
      c / (k : ℚ) < η₀ →
      (c / (k : ℚ)) * ((c - 1) * η₀ + (c - 1) * β * (η₀ - 1)) < ((k : ℚ) * γ + 1) * η₀ →
      β * (η₀ - 1) ≤ (c - 1) * η₀ - ((k : ℚ) / c) * η₀ →
      c * β * (η₀ - 1) ≤ γ * (((c - 1) * η₀ + (c - 1) * β * (η₀ - 1)) / ((k : ℚ) * γ + 1)) →
      Reachable k c γ μ ((c / (k : ℚ)) * μ / (η₀ * γ))

/-- Every reachable state satisfies $1 \le \gamma$. -/
theorem Reachable.one_le_gamma {k : ℕ} {c γ μ β : ℚ} (h : Reachable k c γ μ β) :
    1 ≤ γ := by
  induction h with
  | base => exact le_rfl
  | weaken _ h1 _ _ _ _ => exact h1
  | speedup _ _ _ ih => exact ih
  | batching _ _ ih => exact ih
  | dualComp _ _ hη _ _ _ => exact le_of_lt hη
  | regroup _ _ _ _ _ _ _ _ ih => exact ih

/-- Scaled natural-number state `(gN, muN, bN)` representing `(gN / D, muN / D, bN / D)`. -/
structure ScaledState where
  gN : ℕ
  muN : ℕ
  bN : ℕ
  deriving DecidableEq

/-- Computable `Speedup` step with sound ceiling rounding to grid `1 / D`. -/
def stepSpeedup (k cN cD D : ℕ) : ScaledState → ScaledState
  | ⟨gN, muN, bN⟩ =>
    let den := k * cD * (muN + gN)
    if 0 < gN && 0 < muN && 0 < den then
      let muN2 := (cN * muN * D + den - 1) / den
      if muN2 < muN && cN * muN * D ≤ muN2 * den then ⟨gN, muN2, bN⟩ else ⟨gN, muN, bN⟩
    else ⟨gN, muN, bN⟩

/-- Computable `Batching` step with sound ceiling rounding to grid `1 / D`. -/
def stepBatching (D : ℕ) : ScaledState → ScaledState
  | ⟨gN, muN, bN⟩ =>
    if 0 < gN then
      let bN2 := (muN * D + gN - 1) / gN
      if bN2 < bN && muN * D ≤ bN2 * gN then ⟨gN, muN, bN2⟩ else ⟨gN, muN, bN⟩
    else ⟨gN, muN, bN⟩

/-- Computable `Regroup` step checking all three exact side conditions
and sound ceiling rounding of $\beta'$ to grid `1 / D`. -/
def stepRegroup (k cN cD D : ℕ) : ScaledState → ScaledState
  | ⟨gN, muN, bN⟩ =>
    let dN := cN - cD
    if 0 < gN && k * cD * gN < cN * D then
      let a1L := cN * dN * (D + bN)
      let a1R := k * cD * cD * (k * gN + D)
      let hi1 := if a1R < a1L then min (100 * D) ((cN * dN * bN * D - 1) / (a1L - a1R)) else 100 * D
      let a2L := cN * cD * bN + k * cD * cD * D
      let a2R := cN * dN * D
      let hi2 := if a2R < a2L then min hi1 ((cN * cD * bN * D) / (a2L - a2R)) else hi1
      let a3L := cN * bN * (k * gN + D)
      let a3R := gN * dN * (D + bN)
      let b3L := cN * bN * (k * gN + D)
      let b3R := gN * dN * bN
      let eta0N := if a3R < a3L then min hi2 (((b3L - b3R) * D) / (a3L - a3R)) else hi2
      if D ≤ eta0N && cN * D < k * cD * eta0N &&
          cN * dN * (D * eta0N + bN * (eta0N - D)) < k * cD * cD * (k * gN + D) * eta0N &&
          cN * cD * bN * (eta0N - D) + k * cD * cD * D * eta0N ≤ cN * dN * D * eta0N &&
          cN * bN * (eta0N - D) * (k * gN + D) ≤ gN * dN * (D * eta0N + bN * (eta0N - D)) then
        let denR := k * cD * eta0N * gN
        let bN2 := (cN * muN * D * D + denR - 1) / denR
        if bN2 < bN && cN * muN * D * D ≤ bN2 * denR then ⟨gN, muN, bN2⟩ else ⟨gN, muN, bN⟩
      else ⟨gN, muN, bN⟩
    else ⟨gN, muN, bN⟩

/-- Computable `DualComp` step checking both exact side conditions. -/
def stepDualComp (k cN cD D : ℕ) : ScaledState → ScaledState
  | ⟨gN, muN, bN⟩ =>
    let dN := cN - cD
    let denD := dN * (D + bN)
    if 0 < denD then
      let etaN := (k * cD * gN * D + dN * bN * D) / denD
      if gN < etaN && D < etaN &&
          dN * (D * etaN + bN * (etaN - D)) ≤ k * cD * D * gN &&
          k * cN * bN * (etaN - D) ≤ dN * (D * etaN + bN * (etaN - D)) then
        ⟨etaN, muN, bN⟩
      else ⟨gN, muN, bN⟩
    else ⟨gN, muN, bN⟩

/-- One full alternation-trading round: `Speedup`, `Batching`, 3× `Regroup`, `DualComp`. -/
def autoRound (k cN cD D : ℕ) (s : ScaledState) : ScaledState :=
  let s1 := stepSpeedup k cN cD D s
  let s2 := stepBatching D s1
  let s3 := stepRegroup k cN cD D s2
  let s4 := stepRegroup k cN cD D s3
  let s5 := stepRegroup k cN cD D s4
  stepDualComp k cN cD D s5

/-- Tail-recursive round iterator forcing strict evaluation of `Nat` coordinates per round. -/
def runRoundsAux (k cN cD D : ℕ) : ℕ → ScaledState → ScaledState
  | 0, s => s
  | n + 1, s =>
    let s' := autoRound k cN cD D s
    if s'.gN == 0 && s'.muN == 0 && s'.bN == 0 then s' else runRoundsAux k cN cD D n s'

/-- Boolean certificate check for `n` rounds at rational parameters `c = cN / cD` and grid `D`. -/
def checkCert (k cN cD D n : ℕ) : Bool :=
  let initMu := (D + k - 1) / k
  let final := runRoundsAux k cN cD D n ⟨D, initMu, initMu⟩
  (2 ≤ k) && (cD < cN) && (0 < cD) && (0 < D) && (D ≤ k * initMu) &&
    (D ≤ final.gN) && (cN * final.muN < cD * D)

theorem stepSpeedup_sound (k cN cD D : ℕ) (s : ScaledState)
    (hk : 2 ≤ k) (hcD : 0 < cD) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := stepSpeedup k cN cD D s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  rcases s with ⟨gN, muN, bN⟩
  dsimp only [stepSpeedup]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨⟨hg, hmu⟩, _⟩ := h1
    obtain ⟨_, hle⟩ := h2
    have hk_pos : (0 : ℚ) < (k : ℚ) := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hcD_pos : (0 : ℚ) < (cD : ℚ) := by exact_mod_cast hcD
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hg_pos : (0 : ℚ) < (gN : ℚ) := by exact_mod_cast hg
    have hmu_pos : (0 : ℚ) < (muN : ℚ) := by exact_mod_cast hmu
    have hγ_pos : (0 : ℚ) < (gN : ℚ) / (D : ℚ) := div_pos hg_pos hD_pos
    have hμ_pos : (0 : ℚ) < (muN : ℚ) / (D : ℚ) := div_pos hmu_pos hD_pos
    have hstep := Reachable.speedup hR hγ_pos hμ_pos
    refine Reachable.weaken hstep (Reachable.one_le_gamma hR) le_rfl ?_ le_rfl
    have hsum_pos : (0 : ℚ) < (muN : ℚ) + (gN : ℚ) := by linarith
    have hden_pos : (0 : ℚ) < (k : ℚ) * (cD : ℚ) * ((muN : ℚ) + (gN : ℚ)) := by positivity
    have heq :
        ((cN : ℚ) / (cD : ℚ) / (k : ℚ)) * ((muN : ℚ) / (D : ℚ)) /
          ((muN : ℚ) / (D : ℚ) + (gN : ℚ) / (D : ℚ)) =
        ((cN : ℚ) * (muN : ℚ)) / ((k : ℚ) * (cD : ℚ) * ((muN : ℚ) + (gN : ℚ))) := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos, ne_of_gt hsum_pos]
    rw [heq, div_le_div_iff₀ hden_pos hD_pos]
    exact_mod_cast hle
  · exact hR
  · exact hR

theorem stepBatching_sound (k cN cD D : ℕ) (s : ScaledState) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := stepBatching D s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  rcases s with ⟨gN, muN, bN⟩
  dsimp only [stepBatching]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨_, hle⟩ := h2
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hg_pos : (0 : ℚ) < (gN : ℚ) := by exact_mod_cast h1
    have hγ_pos : (0 : ℚ) < (gN : ℚ) / (D : ℚ) := div_pos hg_pos hD_pos
    have hstep := Reachable.batching hR hγ_pos
    refine Reachable.weaken hstep (Reachable.one_le_gamma hR) le_rfl le_rfl ?_
    have heq : ((muN : ℚ) / (D : ℚ)) / ((gN : ℚ) / (D : ℚ)) = (muN : ℚ) / (gN : ℚ) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hg_pos]
    rw [heq, div_le_div_iff₀ hg_pos hD_pos]
    exact_mod_cast hle
  · exact hR
  · exact hR

theorem stepRegroup_sound (k cN cD D : ℕ) (s : ScaledState)
    (hk : 2 ≤ k) (hc_gt : cD < cN) (hcD : 0 < cD) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := stepRegroup k cN cD D s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  rcases s with ⟨gN, muN, bN⟩
  dsimp only [stepRegroup]
  set dN : ℕ := cN - cD
  set a1L : ℕ := cN * dN * (D + bN)
  set a1R : ℕ := k * cD * cD * (k * gN + D)
  set hi1 : ℕ := if a1R < a1L then min (100 * D) ((cN * dN * bN * D - 1) / (a1L - a1R)) else 100 * D
  set a2L : ℕ := cN * cD * bN + k * cD * cD * D
  set a2R : ℕ := cN * dN * D
  set hi2 : ℕ := if a2R < a2L then min hi1 ((cN * cD * bN * D) / (a2L - a2R)) else hi1
  set a3L : ℕ := cN * bN * (k * gN + D)
  set a3R : ℕ := gN * dN * (D + bN)
  set b3L : ℕ := cN * bN * (k * gN + D)
  set b3R : ℕ := gN * dN * bN
  set eta0N : ℕ := if a3R < a3L then min hi2 (((b3L - b3R) * D) / (a3L - a3R)) else hi2
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
    obtain ⟨hg, hglt⟩ := h1
    obtain ⟨⟨⟨⟨hD_le, heta_gt⟩, hcond1⟩, hcond2⟩, hcond3⟩ := h2
    obtain ⟨_, hble⟩ := h3
    have hk_pos : (0 : ℚ) < (k : ℚ) := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hcD_pos : (0 : ℚ) < (cD : ℚ) := by exact_mod_cast hcD
    have hcN_pos : (0 : ℚ) < (cN : ℚ) := by
      have : (cD : ℚ) < (cN : ℚ) := by exact_mod_cast hc_gt
      linarith
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hg_pos : (0 : ℚ) < (gN : ℚ) := by exact_mod_cast hg
    have hγ_pos : (0 : ℚ) < (gN : ℚ) / (D : ℚ) := div_pos hg_pos hD_pos
    have hdN_eq : (dN : ℚ) = (cN : ℚ) - (cD : ℚ) := by
      change ((cN - cD : ℕ) : ℚ) = (cN : ℚ) - (cD : ℚ)
      exact Nat.cast_sub (le_of_lt hc_gt)
    have heta_sub_eq : ((eta0N - D : ℕ) : ℚ) = (eta0N : ℚ) - (D : ℚ) :=
      Nat.cast_sub hD_le
    have hγ_lt : (gN : ℚ) / (D : ℚ) < (cN : ℚ) / (cD : ℚ) / (k : ℚ) := by
      rw [div_div, div_lt_div_iff₀ hD_pos (by positivity)]
      have hq : (k : ℚ) * (cD : ℚ) * (gN : ℚ) < (cN : ℚ) * (D : ℚ) := by exact_mod_cast hglt
      linarith
    have hη_gt : (cN : ℚ) / (cD : ℚ) / (k : ℚ) < (eta0N : ℚ) / (D : ℚ) := by
      rw [div_div, div_lt_div_iff₀ (by positivity) hD_pos]
      have hq : (cN : ℚ) * (D : ℚ) < (k : ℚ) * (cD : ℚ) * (eta0N : ℚ) := by exact_mod_cast heta_gt
      linarith
    have heta0_pos : (0 : ℚ) < (eta0N : ℚ) := by
      have hpos : (0 : ℚ) < (eta0N : ℚ) / (D : ℚ) := lt_trans (by positivity) hη_gt
      exact (div_pos_iff_of_pos_right hD_pos).mp hpos
    have hkgD_pos : (0 : ℚ) < (k : ℚ) * (gN : ℚ) + (D : ℚ) := by positivity
    have hkg1_pos : (0 : ℚ) < (k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1 := by positivity
    have hC1 :
        ((cN : ℚ) / (cD : ℚ) / (k : ℚ)) *
          (((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
            ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) <
        ((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1) * ((eta0N : ℚ) / (D : ℚ)) := by
      have hq :
          (cN : ℚ) * (dN : ℚ) * ((D : ℚ) * (eta0N : ℚ) + (bN : ℚ) * ((eta0N - D : ℕ) : ℚ)) <
            (k : ℚ) * (cD : ℚ) * (cD : ℚ) * ((k : ℚ) * (gN : ℚ) + (D : ℚ)) * (eta0N : ℚ) := by
        exact_mod_cast hcond1
      rw [hdN_eq, heta_sub_eq] at hq
      have hden : (0 : ℚ) < (k : ℚ) * (cD : ℚ) ^ 2 * (D : ℚ) ^ 2 := by positivity
      have hscaled :
          ((k : ℚ) * (cD : ℚ) ^ 2 * (D : ℚ) ^ 2) *
            (((cN : ℚ) / (cD : ℚ) / (k : ℚ)) *
              (((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
                ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1))) <
          ((k : ℚ) * (cD : ℚ) ^ 2 * (D : ℚ) ^ 2) *
            (((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1) * ((eta0N : ℚ) / (D : ℚ))) := by
        have hl :
            ((k : ℚ) * (cD : ℚ) ^ 2 * (D : ℚ) ^ 2) *
              (((cN : ℚ) / (cD : ℚ) / (k : ℚ)) *
                (((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
                  ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1))) =
            (cN : ℚ) * ((cN : ℚ) - (cD : ℚ)) *
              ((D : ℚ) * (eta0N : ℚ) + (bN : ℚ) * ((eta0N : ℚ) - (D : ℚ))) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos]
        have hr :
            ((k : ℚ) * (cD : ℚ) ^ 2 * (D : ℚ) ^ 2) *
              (((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1) * ((eta0N : ℚ) / (D : ℚ))) =
            (k : ℚ) * (cD : ℚ) * (cD : ℚ) * ((k : ℚ) * (gN : ℚ) + (D : ℚ)) * (eta0N : ℚ) := by
          field_simp [ne_of_gt hD_pos]
        rw [hl, hr]
        exact hq
      exact lt_of_mul_lt_mul_left hscaled (le_of_lt hden)
    have hC2 :
        ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1) ≤
          ((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) -
            ((k : ℚ) / ((cN : ℚ) / (cD : ℚ))) * ((eta0N : ℚ) / (D : ℚ)) := by
      have hq :
          (cN : ℚ) * (cD : ℚ) * (bN : ℚ) * ((eta0N - D : ℕ) : ℚ) +
              (k : ℚ) * (cD : ℚ) * (cD : ℚ) * (D : ℚ) * (eta0N : ℚ) ≤
            (cN : ℚ) * (dN : ℚ) * (D : ℚ) * (eta0N : ℚ) := by
        exact_mod_cast hcond2
      rw [hdN_eq, heta_sub_eq] at hq
      have hden : (0 : ℚ) < (cN : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2 := by positivity
      have hscaled :
          ((cN : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
            (((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) ≤
          ((cN : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
            (((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) -
              ((k : ℚ) / ((cN : ℚ) / (cD : ℚ))) * ((eta0N : ℚ) / (D : ℚ))) := by
        have hl :
            ((cN : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
              (((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) =
            (cN : ℚ) * (cD : ℚ) * (bN : ℚ) * ((eta0N : ℚ) - (D : ℚ)) := by
          field_simp [ne_of_gt hD_pos]
        have hr :
            ((cN : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
              (((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) -
                ((k : ℚ) / ((cN : ℚ) / (cD : ℚ))) * ((eta0N : ℚ) / (D : ℚ))) =
            (cN : ℚ) * ((cN : ℚ) - (cD : ℚ)) * (D : ℚ) * (eta0N : ℚ) -
              (k : ℚ) * (cD : ℚ) * (cD : ℚ) * (D : ℚ) * (eta0N : ℚ) := by
          field_simp [ne_of_gt hcN_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos]
        rw [hl, hr]
        linarith
      exact le_of_mul_le_mul_left hscaled hden
    have hC3 :
        ((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1) ≤
          ((gN : ℚ) / (D : ℚ)) *
            ((((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
              ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) /
              ((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1)) := by
      have hq :
          (cN : ℚ) * (bN : ℚ) * ((eta0N - D : ℕ) : ℚ) * ((k : ℚ) * (gN : ℚ) + (D : ℚ)) ≤
            (gN : ℚ) * (dN : ℚ) *
              ((D : ℚ) * (eta0N : ℚ) + (bN : ℚ) * ((eta0N - D : ℕ) : ℚ)) := by
        exact_mod_cast hcond3
      rw [hdN_eq, heta_sub_eq] at hq
      have hden : (0 : ℚ) < (cD : ℚ) * (D : ℚ) ^ 2 * ((k : ℚ) * (gN : ℚ) + (D : ℚ)) := by
        positivity
      have hscaled :
          ((cD : ℚ) * (D : ℚ) ^ 2 * ((k : ℚ) * (gN : ℚ) + (D : ℚ))) *
            (((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) ≤
          ((cD : ℚ) * (D : ℚ) ^ 2 * ((k : ℚ) * (gN : ℚ) + (D : ℚ))) *
            (((gN : ℚ) / (D : ℚ)) *
              ((((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
                ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) /
                ((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1))) := by
        have hl :
            ((cD : ℚ) * (D : ℚ) ^ 2 * ((k : ℚ) * (gN : ℚ) + (D : ℚ))) *
              (((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) =
            (cN : ℚ) * (bN : ℚ) * ((eta0N : ℚ) - (D : ℚ)) *
              ((k : ℚ) * (gN : ℚ) + (D : ℚ)) := by
          field_simp [ne_of_gt hcD_pos, ne_of_gt hD_pos]
        have hr :
            ((cD : ℚ) * (D : ℚ) ^ 2 * ((k : ℚ) * (gN : ℚ) + (D : ℚ))) *
              (((gN : ℚ) / (D : ℚ)) *
                ((((cN : ℚ) / (cD : ℚ) - 1) * ((eta0N : ℚ) / (D : ℚ)) +
                  ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((eta0N : ℚ) / (D : ℚ) - 1)) /
                  ((k : ℚ) * ((gN : ℚ) / (D : ℚ)) + 1))) =
            (gN : ℚ) * ((cN : ℚ) - (cD : ℚ)) *
              ((D : ℚ) * (eta0N : ℚ) + (bN : ℚ) * ((eta0N : ℚ) - (D : ℚ))) := by
          field_simp [ne_of_gt hcD_pos, ne_of_gt hD_pos, ne_of_gt hkg1_pos, ne_of_gt hkgD_pos]
        rw [hl, hr]
        exact hq
      exact le_of_mul_le_mul_left hscaled hden
    have hstep := Reachable.regroup ((eta0N : ℚ) / (D : ℚ)) hR hγ_pos hγ_lt hη_gt hC1 hC2 hC3
    refine Reachable.weaken hstep (Reachable.one_le_gamma hR) le_rfl le_rfl ?_
    have hdenR_pos : (0 : ℚ) < (k : ℚ) * (cD : ℚ) * (eta0N : ℚ) * (gN : ℚ) := by positivity
    have heq :
        ((cN : ℚ) / (cD : ℚ) / (k : ℚ)) * ((muN : ℚ) / (D : ℚ)) /
          (((eta0N : ℚ) / (D : ℚ)) * ((gN : ℚ) / (D : ℚ))) =
        ((cN : ℚ) * (muN : ℚ) * (D : ℚ)) /
          ((k : ℚ) * (cD : ℚ) * (eta0N : ℚ) * (gN : ℚ)) := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos,
        ne_of_gt heta0_pos, ne_of_gt hg_pos]
    rw [heq, div_le_div_iff₀ hdenR_pos hD_pos]
    exact_mod_cast hble
  · exact hR
  · exact hR
  · exact hR

theorem stepDualComp_sound (k cN cD D : ℕ) (s : ScaledState)
    (hk : 2 ≤ k) (hc_gt : cD < cN) (hcD : 0 < cD) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := stepDualComp k cN cD D s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  rcases s with ⟨gN, muN, bN⟩
  dsimp only [stepDualComp]
  set dN : ℕ := cN - cD
  set denD : ℕ := dN * (D + bN)
  set etaN : ℕ := (k * cD * gN * D + dN * bN * D) / denD
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨_, hgtD⟩, hdc1⟩, hdc2⟩ := h2
    have hk_pos : (0 : ℚ) < (k : ℚ) := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hcD_pos : (0 : ℚ) < (cD : ℚ) := by exact_mod_cast hcD
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hdN_eq : (dN : ℚ) = (cN : ℚ) - (cD : ℚ) := by
      change ((cN - cD : ℕ) : ℚ) = (cN : ℚ) - (cD : ℚ)
      exact Nat.cast_sub (le_of_lt hc_gt)
    have heta_sub_eq : ((etaN - D : ℕ) : ℚ) = (etaN : ℚ) - (D : ℚ) :=
      Nat.cast_sub (le_of_lt hgtD)
    have hη_gt1 : (1 : ℚ) < (etaN : ℚ) / (D : ℚ) := by
      rw [one_lt_div hD_pos]
      exact_mod_cast hgtD
    have hden : (0 : ℚ) < (k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2 := by positivity
    have hDC1 :
        (((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
          ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
            (k : ℚ) ≤ (gN : ℚ) / (D : ℚ) := by
      have hq :
          (dN : ℚ) * ((D : ℚ) * (etaN : ℚ) + (bN : ℚ) * ((etaN - D : ℕ) : ℚ)) ≤
            (k : ℚ) * (cD : ℚ) * (D : ℚ) * (gN : ℚ) := by
        exact_mod_cast hdc1
      rw [hdN_eq, heta_sub_eq] at hq
      have hscaled :
          ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
            ((((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
              ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
                (k : ℚ)) ≤
          ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) * ((gN : ℚ) / (D : ℚ)) := by
        have hl :
            ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
              ((((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
                ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
                  (k : ℚ)) =
            ((cN : ℚ) - (cD : ℚ)) *
              ((D : ℚ) * (etaN : ℚ) + (bN : ℚ) * ((etaN : ℚ) - (D : ℚ))) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos]
        have hr :
            ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) * ((gN : ℚ) / (D : ℚ)) =
            (k : ℚ) * (cD : ℚ) * (D : ℚ) * (gN : ℚ) := by
          field_simp [ne_of_gt hD_pos]
        rw [hl, hr]
        exact hq
      exact le_of_mul_le_mul_left hscaled hden
    have hDC2 :
        ((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1) ≤
          (((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
            ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
              (k : ℚ) := by
      have hq :
          (k : ℚ) * (cN : ℚ) * (bN : ℚ) * ((etaN - D : ℕ) : ℚ) ≤
            (dN : ℚ) * ((D : ℚ) * (etaN : ℚ) + (bN : ℚ) * ((etaN - D : ℕ) : ℚ)) := by
        exact_mod_cast hdc2
      rw [hdN_eq, heta_sub_eq] at hq
      have hscaled :
          ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
            (((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) ≤
          ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
            ((((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
              ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
                (k : ℚ)) := by
        have hl :
            ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
              (((cN : ℚ) / (cD : ℚ)) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) =
            (k : ℚ) * (cN : ℚ) * (bN : ℚ) * ((etaN : ℚ) - (D : ℚ)) := by
          field_simp [ne_of_gt hcD_pos, ne_of_gt hD_pos]
        have hr :
            ((k : ℚ) * (cD : ℚ) * (D : ℚ) ^ 2) *
              ((((cN : ℚ) / (cD : ℚ) - 1) * ((etaN : ℚ) / (D : ℚ)) +
                ((cN : ℚ) / (cD : ℚ) - 1) * ((bN : ℚ) / (D : ℚ)) * ((etaN : ℚ) / (D : ℚ) - 1)) /
                  (k : ℚ)) =
            ((cN : ℚ) - (cD : ℚ)) *
              ((D : ℚ) * (etaN : ℚ) + (bN : ℚ) * ((etaN : ℚ) - (D : ℚ))) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hcD_pos, ne_of_gt hD_pos]
        rw [hl, hr]
        exact hq
      exact le_of_mul_le_mul_left hscaled hden
    exact Reachable.dualComp ((etaN : ℚ) / (D : ℚ)) hR hη_gt1 hDC1 hDC2
  · exact hR
  · exact hR

theorem autoRound_sound (k cN cD D : ℕ) (s : ScaledState)
    (hk : 2 ≤ k) (hc_gt : cD < cN) (hcD : 0 < cD) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := autoRound k cN cD D s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  dsimp only [autoRound]
  have h1 := stepSpeedup_sound k cN cD D s hk hcD hD hR
  have h2 := stepBatching_sound k cN cD D _ hD h1
  have h3 := stepRegroup_sound k cN cD D _ hk hc_gt hcD hD h2
  have h4 := stepRegroup_sound k cN cD D _ hk hc_gt hcD hD h3
  have h5 := stepRegroup_sound k cN cD D _ hk hc_gt hcD hD h4
  exact stepDualComp_sound k cN cD D _ hk hc_gt hcD hD h5

theorem runRoundsAux_sound (k cN cD D : ℕ) (n : ℕ) (s : ScaledState)
    (hk : 2 ≤ k) (hc_gt : cD < cN) (hcD : 0 < cD) (hD : 0 < D)
    (hR : Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s.gN : ℚ) / (D : ℚ)) ((s.muN : ℚ) / (D : ℚ)) ((s.bN : ℚ) / (D : ℚ))) :
    let s' := runRoundsAux k cN cD D n s
    Reachable k ((cN : ℚ) / (cD : ℚ))
      ((s'.gN : ℚ) / (D : ℚ)) ((s'.muN : ℚ) / (D : ℚ)) ((s'.bN : ℚ) / (D : ℚ)) := by
  induction n generalizing s with
  | zero => exact hR
  | succ n ih =>
      dsimp only [runRoundsAux]
      have hstep := autoRound_sound k cN cD D s hk hc_gt hcD hD hR
      split_ifs
      · exact hstep
      · exact ih (autoRound k cN cD D s) hstep

/-- Soundness theorem for the computable certificate checker `checkCert`. -/
theorem certify_sound (k cN cD D n : ℕ)
    (hcert : checkCert k cN cD D n = true) :
    ∃ γ μ β : ℚ,
      Reachable k ((cN : ℚ) / (cD : ℚ)) γ μ β ∧
      ((cN : ℚ) / (cD : ℚ)) * μ < 1 := by
  unfold checkCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨hk, hc_gt⟩, hcD⟩, hD⟩, hinit⟩, _hg_ge⟩, hfinal⟩ := hcert
  let initMu := (D + k - 1) / k
  have hk_pos : (0 : ℚ) < (k : ℚ) := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hbase :
      Reachable k ((cN : ℚ) / (cD : ℚ))
        ((D : ℚ) / (D : ℚ)) ((initMu : ℚ) / (D : ℚ)) ((initMu : ℚ) / (D : ℚ)) := by
    have h1_eq : (D : ℚ) / (D : ℚ) = 1 := div_self (ne_of_gt hD_pos)
    have h1_ge : (1 : ℚ) ≤ (D : ℚ) / (D : ℚ) := by rw [h1_eq]
    have h1_le : (D : ℚ) / (D : ℚ) ≤ 1 := by rw [h1_eq]
    have h2 : 1 / (k : ℚ) ≤ (initMu : ℚ) / (D : ℚ) := by
      rw [div_le_div_iff₀ hk_pos hD_pos, one_mul]
      have hq : (D : ℚ) ≤ (k : ℚ) * (initMu : ℚ) := by exact_mod_cast hinit
      linarith
    exact Reachable.weaken Reachable.base h1_ge h1_le h2 h2
  let s := runRoundsAux k cN cD D n ⟨D, initMu, initMu⟩
  refine ⟨(s.gN : ℚ) / (D : ℚ), (s.muN : ℚ) / (D : ℚ), (s.bN : ℚ) / (D : ℚ), ?_, ?_⟩
  · exact runRoundsAux_sound k cN cD D n ⟨D, initMu, initMu⟩ hk hc_gt hcD hD hbase
  · have hcD_pos : (0 : ℚ) < (cD : ℚ) := by exact_mod_cast hcD
    have hprod_pos : (0 : ℚ) < (cD : ℚ) * (D : ℚ) := by positivity
    rw [div_mul_div_comm, div_lt_one hprod_pos]
    exact_mod_cast hfinal

/-- Theorem 2 certified finite-round regrouping refutation for $k = 2$ at $c = 2.9435$
(strictly beating Theorem 1's $2.934337$ and Buss--Williams' $2.903212$). -/
theorem theorem2_cert_k2 :
    ∃ γ μ β : ℚ,
      Reachable 2 (29435 / 10000) γ μ β ∧ (29435 / 10000 : ℚ) * μ < 1 := by
  simpa using certify_sound 2 29435 10000 100000 106 rfl

set_option maxRecDepth 2048 in
/-- Theorem 2 certified finite-round regrouping refutation for $k = 3$ at $c = 3.9619$
(strictly beating Theorem 1's $3.956541$ and Buss--Williams' $3.942820$). -/
theorem theorem2_cert_k3 :
    ∃ γ μ β : ℚ,
      Reachable 3 (39619 / 10000) γ μ β ∧ (39619 / 10000 : ℚ) * μ < 1 := by
  simpa using certify_sound 3 39619 10000 1000000 251 rfl

/-- Theorem 2 certified finite-round regrouping refutation for $k = 4$ at $c = 4.9718$
(strictly beating Theorem 1's $4.969649$ and Buss--Williams' $4.962389$). -/
theorem theorem2_cert_k4 :
    ∃ γ μ β : ℚ,
      Reachable 4 (49718 / 10000) γ μ β ∧ (49718 / 10000 : ℚ) * μ < 1 := by
  simpa using certify_sound 4 49718 10000 1000000 138 rfl

set_option maxRecDepth 2048 in
/-- Theorem 2 certified finite-round regrouping refutation for $k = 5$ at $c = 5.9787$
(strictly beating Theorem 1's $5.977742$ and Buss--Williams' $5.973443$). -/
theorem theorem2_cert_k5 :
    ∃ γ μ β : ℚ,
      Reachable 5 (59787 / 10000) γ μ β ∧ (59787 / 10000 : ℚ) * μ < 1 := by
  simpa using certify_sound 5 59787 10000 10000000 145 rfl

end SigmaKSat
