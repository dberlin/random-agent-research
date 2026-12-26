module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Directional Affine Dispersers, SROLBPs, and Sign-Rank Lower Bounds (`PEER32`)

Formal verification of the core algebraic, combinatorial, degree-separation,
dimension-survival, parameter-hierarchy, and Grothendieck-free cut-norm to
spectral-norm theorems used in the Directional Affine SROLBP proof.
-/

namespace DirectionalAffineSrolbp

open scoped BigOperators

/-! ## 1. Cover-Free Polynomial Graph Set -/

/-- Over any finite field `F`, two distinct polynomials of degree `< d` (with `d ≤ |F|`)
disagree on strictly more than `|F| - d` points of `F`. -/
theorem cover_free_poly_diff_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p q : Polynomial F} {d : ℕ}
    (hne : p ≠ q) (hp : p.natDegree < d) (hq : q.natDegree < d)
    (hd : d ≤ Fintype.card F) :
    Fintype.card F - d < (Finset.univ.filter (fun a : F => p.eval a ≠ q.eval a)).card := by
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree < d := by
    calc (p - q).natDegree
        ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
      _ < d := max_lt hp hq
  have hroots_card : (Finset.univ.filter (fun a : F => p.eval a = q.eval a)).card < d := by
    have hsub : Finset.univ.filter (fun a : F => p.eval a = q.eval a) ⊆ (p - q).roots.toFinset := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, ha, sub_self]
    calc (Finset.univ.filter (fun a : F => p.eval a = q.eval a)).card
        ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
      _ < d := hdeg
  have hpart :
      (Finset.univ.filter (fun a : F => p.eval a = q.eval a)).card +
      (Finset.univ.filter (fun a : F => p.eval a ≠ q.eval a)).card = Fintype.card F := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (p.eval a = q.eval a)
    · rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  omega

/-- Corollary: the symmetric-difference / set-difference of the graphs of two distinct
degree-`< d` polynomials over `F` (`d ≤ |F|`) is nonempty. -/
theorem cover_free_poly_diff_nonempty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p q : Polynomial F} {d : ℕ}
    (hne : p ≠ q) (hp : p.natDegree < d) (hq : q.natDegree < d)
    (hd : d ≤ Fintype.card F) :
    ∃ a : F, p.eval a ≠ q.eval a := by
  have hpos : 0 < (Finset.univ.filter (fun a : F => p.eval a ≠ q.eval a)).card := by
    have h := cover_free_poly_diff_card hne hp hq hd
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-- Concrete cover-free size check: for `q' ≥ m` and `m ≥ 4`, `q' - m / 4 ≥ 3 * m / 4 ≥ 1`. -/
theorem cover_free_size_ge_one {q' m : ℕ} (hq' : m ≤ q') (hm : 4 ≤ m) :
    1 ≤ q' - m / 4 ∧ 3 * m / 4 ≤ q' - m / 4 := by
  omega

/-! ## 2. Reversed-Degree Ladder Strict Separation -/

/-- Strict separation between the maximum Round-3 seed degree and the minimum Round-4 degree
when `R₃ = R₂ + 2 * Q^2` and `p, p_star < Q^2`. -/
theorem round3_lt_round4_degree {R₂ Q p p_star : ℕ}
    (hp : p < Q ^ 2) (hp_star : p_star < Q ^ 2) :
    2 * (R₂ + p) + 3 < 2 * (R₂ + 2 * Q ^ 2 - p_star) + 3 := by
  omega

/-- Monotonicity of the descending Round-4 degree ladder: `p_star < p ≤ R₃` implies
`2 * (R₃ - p) + 3 < 2 * (R₃ - p_star) + 3`. -/
theorem round4_desc_lt_pstar {R₃ p p_star : ℕ}
    (hlt : p_star < p) (hle : p ≤ R₃) :
    2 * (R₃ - p) + 3 < 2 * (R₃ - p_star) + 3 := by
  omega

/-- Case B degree separation against the intersection subspace `W = Z ∩ (Z' + d)`:
for `R₂ = m^5` and any `p_min : ℕ`, `m^5 < 2 * (R₂ + p_min) + 2`. -/
theorem caseB_degree_separation (m p_min : ℕ) :
    m ^ 5 < 2 * (m ^ 5 + p_min) + 2 := by
  omega

/-! ## 3. Subspace Codimension & Dimension Survival -/

/-- Case A subspace dimension survival: with `e = m^27`, `dimU ≥ m^31`, and `m ≥ 4`,
subtracting `4 * m * (e * m)` leaves dimension at least `e`. -/
theorem caseA_subspace_dim_ge_e {m dimU : ℕ} (hm : 4 ≤ m) (hdim : m ^ 31 ≤ dimU) :
    m ^ 27 ≤ dimU - 4 * m * (m ^ 27 * m) := by
  have h1 : 4 * m * (m ^ 27 * m) + m ^ 27 = (4 * m ^ 2 + 1) * m ^ 27 := by ring
  have h2 : m ^ 31 = m ^ 4 * m ^ 27 := by ring
  have h3 : 4 * m ^ 2 + 1 ≤ m ^ 4 := by
    have hm2 : 16 ≤ m ^ 2 := by nlinarith
    nlinarith
  have h4 : (4 * m ^ 2 + 1) * m ^ 27 ≤ m ^ 4 * m ^ 27 := Nat.mul_le_mul_right _ h3
  omega

/-- Case B subspace dimension survival: with `e = m^27`, `dimU ≥ m^31`, and `m ≥ 4`,
subtracting `e * m` leaves dimension at least `e`. -/
theorem caseB_subspace_dim_ge_e {m dimU : ℕ} (hm : 4 ≤ m) (hdim : m ^ 31 ≤ dimU) :
    m ^ 27 ≤ dimU - m ^ 27 * m := by
  have h1 : m ^ 27 * m + m ^ 27 = (m + 1) * m ^ 27 := by ring
  have h2 : m ^ 31 = m ^ 4 * m ^ 27 := by ring
  have h3 : m + 1 ≤ m ^ 4 := by
    have hm2 : 16 ≤ m ^ 2 := by nlinarith
    nlinarith
  have h4 : (m + 1) * m ^ 27 ≤ m ^ 4 * m ^ 27 := Nat.mul_le_mul_right _ h3
  omega

/-- Threshold verification `e ≥ 3 * N / T` with `T = 6 * m`:
if `N ≤ 2 * e * m`, then `3 * N ≤ 6 * m * e`. -/
theorem t_threshold_bound {N e m : ℕ} (hN : N ≤ 2 * e * m) :
    3 * N ≤ 6 * m * e := by
  linarith

/-! ## 4. Parameter & Error Exponent Hierarchy -/

/-- For `m ≥ 20`, `2 * m + 4 * m^2 < m^4 / 2`. -/
theorem polylog_dim_error_bound {m : ℕ} (hm : 20 ≤ m) :
    2 * m + 4 * m ^ 2 < m ^ 4 / 2 := by
  have h : 2 * (2 * m + 4 * m ^ 2) + 1 < m ^ 4 := by
    have hm2 : 400 ≤ m ^ 2 := by nlinarith
    nlinarith
  omega

/-- Pre-Fourier conditioned error exponent bound: for `m ≥ 20`,
`2 ^ (2 * m + 4 * m^2 - m^4) < 2 ^ (-m^4 / 2)` as real powers of `2`. -/
theorem round4_fourier_bias_le {m : ℕ} (hm : 20 ≤ m) :
    (2 : ℝ) ^ ((2 * m + 4 * m ^ 2 : ℝ) - (m ^ 4 : ℝ)) <
      (2 : ℝ) ^ (-(m ^ 4 : ℝ) / 2) := by
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
  have hnat : 2 * (2 * m + 4 * m ^ 2) < m ^ 4 := by
    have hm2 : 400 ≤ m ^ 2 := by nlinarith
    nlinarith
  have hreal : (2 * (2 * m + 4 * m ^ 2) : ℝ) < (m ^ 4 : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Exact rational exponent separation: `1 / 31 - 1 / 120 > 1 / 70`,
justifying `L = Ω(k^{1/31 - 1/120}) ≫ 2 k^{1/70}`. -/
theorem exponent_gap_check : (1 : ℚ) / 31 - 1 / 120 > 1 / 70 := by
  norm_num

/-! ## 5. Grothendieck-Free Cut-Norm to Spectral-Norm Bound & Sign-Rank -/

/-- Helper: Cauchy-Schwarz `ℓ₁ ≤ √K · ℓ₂` on `Fin K → ℝ`. -/
private lemma sum_abs_le_sqrt_card {K : ℕ} (v : Fin K → ℝ)
    (hv : ∑ i : Fin K, (v i) ^ 2 ≤ 1) :
    ∑ i : Fin K, |v i| ≤ Real.sqrt (K : ℝ) := by
  have hcs : (∑ i : Fin K, |v i| * (1 : ℝ)) ^ 2 ≤
      (∑ i : Fin K, |v i| ^ 2) * (∑ _i : Fin K, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|) (fun _ => (1 : ℝ))
  have hsq : (∑ i : Fin K, |v i|) ^ 2 ≤ (K : ℝ) := by
    have h1 : ∑ i : Fin K, |v i| ^ 2 = ∑ i : Fin K, (v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => sq_abs (v i)
    have h2 : ∑ _i : Fin K, (1 : ℝ) ^ 2 = (K : ℝ) := by simp
    have h3 : (∑ i : Fin K, |v i|) ^ 2 ≤ (∑ i : Fin K, (v i) ^ 2) * (K : ℝ) := by
      simpa [h1, h2] using hcs
    calc (∑ i : Fin K, |v i|) ^ 2
        ≤ (∑ i : Fin K, (v i) ^ 2) * (K : ℝ) := h3
      _ ≤ 1 * (K : ℝ) := by gcongr
      _ = (K : ℝ) := one_mul _
  exact Real.le_sqrt_of_sq_le hsq

/-- Helper: the `ℓ₁` norm of the large-entry truncation `{i | |v i| > τ}` is at most `1 / τ`. -/
private lemma sum_abs_big_le_inv_tau {K : ℕ} (v : Fin K → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hv : ∑ i : Fin K, (v i) ^ 2 ≤ 1) :
    ∑ i : Fin K, |if |v i| > τ then v i else 0| ≤ 1 / τ := by
  have hterm : ∀ i : Fin K, |if |v i| > τ then v i else 0| ≤ (v i) ^ 2 / τ := by
    intro i
    split_ifs with h
    · rw [le_div_iff₀ hτ, ← sq_abs]
      nlinarith [abs_nonneg (v i)]
    · rw [abs_zero]
      exact div_nonneg (sq_nonneg (v i)) hτ.le
  calc ∑ i : Fin K, |if |v i| > τ then v i else 0|
      ≤ ∑ i : Fin K, (v i) ^ 2 / τ := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin K, (v i) ^ 2) / τ := (Finset.sum_div _ _ _).symm
    _ ≤ 1 / τ := div_le_div_of_nonneg_right hv hτ.le

/-- Grothendieck-free truncation splitting bound:
for any `K × K` matrix `M` with entries `|M i j| ≤ 1` and `∞ → 1` norm at most `4 * δ * K^2`,
and any unit-ball vectors `x, y` (`‖x‖₂ ≤ 1`, `‖y‖₂ ≤ 1`) and threshold `τ > 0`,
splitting `x = x_big + x_small` and `y = y_big + y_small` at threshold `τ` gives
`|xᵀ M y| ≤ 2 * √K / τ + 4 * τ^2 * δ * K^2`. -/
theorem cut_norm_truncation_split {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (δ τ : ℝ)
    (hτ : 0 < τ)
    (hM_entry : ∀ i j, |M i j| ≤ 1)
    (hM_cut : ∀ u v : Fin K → ℝ, (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j| ≤ 4 * δ * (K : ℝ) ^ 2)
    (x y : Fin K → ℝ)
    (hx : ∑ i : Fin K, (x i) ^ 2 ≤ 1)
    (hy : ∑ j : Fin K, (y j) ^ 2 ≤ 1) :
    |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j| ≤
      2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := by
  let x_big : Fin K → ℝ := fun i => if |x i| > τ then x i else 0
  let x_small : Fin K → ℝ := fun i => if |x i| > τ then 0 else x i
  let y_big : Fin K → ℝ := fun j => if |y j| > τ then y j else 0
  let y_small : Fin K → ℝ := fun j => if |y j| > τ then 0 else y j
  have hsplit :
      (∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j) =
      (∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j) +
      (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j) +
      (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hxi : x i = x_big i + x_small i := by
      dsimp only [x_big, x_small]; split_ifs <;> ring
    have hyj : y j = y_big j + y_small j := by
      dsimp only [y_big, y_small]; split_ifs <;> ring
    rw [hxi, hyj]; ring
  -- Term 1: |x_bigᵀ M y| ≤ √K / τ
  have hT1 : |∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j| ≤ Real.sqrt (K : ℝ) / τ := by
    have h1 : |∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j| ≤
        (∑ i : Fin K, |x_big i|) * (∑ j : Fin K, |y j|) := by
      calc |∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j|
          ≤ ∑ i : Fin K, |∑ j : Fin K, x_big i * M i j * y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, ∑ j : Fin K, |x_big i * M i j * y j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, ∑ j : Fin K, |x_big i| * |y j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            calc |x_big i| * |M i j| * |y j|
                ≤ |x_big i| * 1 * |y j| := by gcongr; exact hM_entry i j
              _ = |x_big i| * |y j| := by ring
        _ = (∑ i : Fin K, |x_big i|) * (∑ j : Fin K, |y j|) := by
            rw [Finset.sum_mul_sum]
    have hxb : ∑ i : Fin K, |x_big i| ≤ 1 / τ := sum_abs_big_le_inv_tau x τ hτ hx
    have hy1 : ∑ j : Fin K, |y j| ≤ Real.sqrt (K : ℝ) := sum_abs_le_sqrt_card y hy
    calc |∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j|
        ≤ (∑ i : Fin K, |x_big i|) * (∑ j : Fin K, |y j|) := h1
      _ ≤ (1 / τ) * Real.sqrt (K : ℝ) := by gcongr
      _ = Real.sqrt (K : ℝ) / τ := by ring
  -- Term 2: |x_smallᵀ M y_big| ≤ √K / τ
  have hT2 : |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j| ≤ Real.sqrt (K : ℝ) / τ := by
    have h1 : |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j| ≤
        (∑ i : Fin K, |x_small i|) * (∑ j : Fin K, |y_big j|) := by
      calc |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j|
          ≤ ∑ i : Fin K, |∑ j : Fin K, x_small i * M i j * y_big j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, ∑ j : Fin K, |x_small i * M i j * y_big j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, ∑ j : Fin K, |x_small i| * |y_big j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            calc |x_small i| * |M i j| * |y_big j|
                ≤ |x_small i| * 1 * |y_big j| := by gcongr; exact hM_entry i j
              _ = |x_small i| * |y_big j| := by ring
        _ = (∑ i : Fin K, |x_small i|) * (∑ j : Fin K, |y_big j|) := by
            rw [Finset.sum_mul_sum]
    have hxs : ∑ i : Fin K, |x_small i| ≤ Real.sqrt (K : ℝ) := by
      calc ∑ i : Fin K, |x_small i|
          ≤ ∑ i : Fin K, |x i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [x_small]; split_ifs <;> simp [abs_nonneg]
        _ ≤ Real.sqrt (K : ℝ) := sum_abs_le_sqrt_card x hx
    have hyb : ∑ j : Fin K, |y_big j| ≤ 1 / τ := sum_abs_big_le_inv_tau y τ hτ hy
    calc |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j|
        ≤ (∑ i : Fin K, |x_small i|) * (∑ j : Fin K, |y_big j|) := h1
      _ ≤ Real.sqrt (K : ℝ) * (1 / τ) := by gcongr
      _ = Real.sqrt (K : ℝ) / τ := by ring
  -- Term 3: |x_smallᵀ M y_small| ≤ 4 * τ^2 * δ * K^2
  have hT3 : |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j| ≤
      4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := by
    let u : Fin K → ℝ := fun i => x_small i / τ
    let v : Fin K → ℝ := fun j => y_small j / τ
    have hu : ∀ i, |u i| ≤ 1 := by
      intro i
      dsimp only [u, x_small]
      rw [abs_div, abs_of_pos hτ, div_le_one hτ]
      split_ifs with h
      · rw [abs_zero]; exact hτ.le
      · exact not_lt.mp h
    have hv : ∀ j, |v j| ≤ 1 := by
      intro j
      dsimp only [v, y_small]
      rw [abs_div, abs_of_pos hτ, div_le_one hτ]
      split_ifs with h
      · rw [abs_zero]; exact hτ.le
      · exact not_lt.mp h
    have hscale :
        (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j) =
        τ ^ 2 * (∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [u, v]
      field_simp [hτ.ne']
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have hcut := hM_cut u v hu hv
    calc τ ^ 2 * |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j|
        ≤ τ ^ 2 * (4 * δ * (K : ℝ) ^ 2) := by gcongr
      _ = 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := by ring
  -- Combine the three bounds
  rw [hsplit]
  calc |(∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j) +
        (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j) +
        (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j)|
      ≤ |(∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j) +
         (∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j)| +
        |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j| := abs_add_le _ _
    _ ≤ |∑ i : Fin K, ∑ j : Fin K, x_big i * M i j * y j| +
        |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_big j| +
        |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j| := by
        gcongr; exact abs_add_le _ _
    _ ≤ Real.sqrt (K : ℝ) / τ + Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := by
        linarith
    _ = 2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := by ring

/-- Grothendieck-free cut-norm to spectral-norm bound:
plugging `τ = (2 * δ) ^ (-(1/3 : ℝ)) / √K` yields
`|xᵀ M y| ≤ 6 * (2 * δ) ^ (1/3 : ℝ) * K` (in fact `≤ 4 * (2 * δ) ^ (1/3 : ℝ) * K`). -/
theorem cut_norm_to_spectral_norm {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (δ : ℝ)
    (hK : 0 < K) (hδ : 0 < δ)
    (hM_entry : ∀ i j, |M i j| ≤ 1)
    (hM_cut : ∀ u v : Fin K → ℝ, (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j| ≤ 4 * δ * (K : ℝ) ^ 2)
    (x y : Fin K → ℝ)
    (hx : ∑ i : Fin K, (x i) ^ 2 ≤ 1)
    (hy : ∑ j : Fin K, (y j) ^ 2 ≤ 1) :
    |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j| ≤
      6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2δ_pos : (0 : ℝ) < 2 * δ := by positivity
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  let τ : ℝ := (2 * δ) ^ (-(1 / 3 : ℝ)) / Real.sqrt (K : ℝ)
  have hτ_pos : 0 < τ := div_pos (Real.rpow_pos_of_pos h2δ_pos _) hsqrtK_pos
  have hsplit := cut_norm_truncation_split M δ τ hτ_pos hM_entry hM_cut x y hx hy
  have hterm1 : 2 * Real.sqrt (K : ℝ) / τ = 2 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
    dsimp only [τ]
    rw [div_div_eq_mul_div, mul_assoc, Real.mul_self_sqrt hK_pos.le,
      Real.rpow_neg h2δ_pos.le, div_inv_eq_mul]
    ring
  have hterm2 : 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 = 2 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hK_pos.le]
    have hrpow : ((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 * (2 * δ) = (2 * δ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((2 * δ) ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_mul h2δ_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (2 * δ)]
      rw [← Real.rpow_add h2δ_pos]
      norm_num
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    calc 4 * (((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 / (K : ℝ)) * δ * (K : ℝ) ^ 2
        = 2 * (((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 * (2 * δ)) * (K : ℝ) := by
          field_simp [hK_ne]; ring
      _ = 2 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by rw [hrpow]
  have hpow_nonneg : 0 ≤ (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by positivity
  calc |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j|
      ≤ 2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * δ * (K : ℝ) ^ 2 := hsplit
    _ = 4 * ((2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ)) := by rw [hterm1, hterm2]; ring
    _ ≤ 6 * ((2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ)) := by linarith
    _ = 6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by ring

/-- Forster's sign-rank lower bound arithmetic step:
combining `sign_rank ≥ K / ‖M‖_op` with `‖M‖_op ≤ 6 * (2 * δ)^(1/3) * K` gives
`K / ‖M‖_op ≥ (2 * δ)^(-1/3) / 6`. -/
theorem forster_sign_rank_lower {K : ℕ} {δ opNorm : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hop_pos : 0 < opNorm)
    (hop_le : opNorm ≤ 6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ)) :
    (2 * δ) ^ (-(1 / 3 : ℝ)) / 6 ≤ (K : ℝ) / opNorm := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2δ_pos : (0 : ℝ) < 2 * δ := by positivity
  have hpow_pos : 0 < (2 * δ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h2δ_pos _
  have hdenom_pos : 0 < 6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by positivity
  have hstep : (K : ℝ) / (6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ)) ≤ (K : ℝ) / opNorm :=
    div_le_div_of_nonneg_left hK_pos.le hop_pos hop_le
  have hsimp : (K : ℝ) / (6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ)) =
      (2 * δ) ^ (-(1 / 3 : ℝ)) / 6 := by
    rw [Real.rpow_neg h2δ_pos.le]
    field_simp [hK_pos.ne', hpow_pos.ne']
  rwa [hsimp] at hstep

/-- Min-entropy shift check for `k₀ = k / 2`:
whenever `k₀ ^ c + 1 ≤ k / 2`, we have `2 ^ (k / 2) ≤ 2 * 2 ^ (-k₀ ^ c) * 2 ^ k`. -/
theorem min_entropy_shift_check {k k₀ c : ℝ}
    (hshift : k₀ ^ c + 1 ≤ k / 2) :
    (2 : ℝ) ^ (k / 2) ≤ 2 * (2 : ℝ) ^ (-(k₀ ^ c)) * (2 : ℝ) ^ k := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hlhs : 2 * (2 : ℝ) ^ (-(k₀ ^ c)) * (2 : ℝ) ^ k =
      (2 : ℝ) ^ (1 + -(k₀ ^ c) + k) := by
    conv_lhs => left; left; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos]
  rw [hlhs]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)

end DirectionalAffineSrolbp
