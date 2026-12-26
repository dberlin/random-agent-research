module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Directional Affine Extractors, SROLBPs, and Hereditary Sign-Rank Lower Bounds

Formal verification of the core algebraic, combinatorial, degree-separation,
dimension-survival, root-counting, parameter-hierarchy, and Grothendieck-free
cut-norm to spectral-norm theorems used in the paper.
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

/-- Guardrail 3 bad-point root-counting bound:
if `W ≠ 0` has degree `< e * n` (the folded Wronskian) and `fd ≠ 0` has degree `< n`
(the shift polynomial `f_d`), then strictly fewer than `e * n + n` field elements are roots
of `W` or `fd` (in particular at most `e * n + n`). -/
theorem guardrail3_bad_points_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {W fd : Polynomial K} {e n : ℕ}
    (hW_ne : W ≠ 0) (hfd_ne : fd ≠ 0)
    (hW_deg : W.natDegree < e * n) (hfd_deg : fd.natDegree < n) :
    (Finset.univ.filter (fun z : K => W.eval z = 0 ∨ fd.eval z = 0)).card ≤ e * n + n := by
  have hsub : Finset.univ.filter (fun z : K => W.eval z = 0 ∨ fd.eval z = 0) ⊆
      W.roots.toFinset ∪ fd.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset,
      Polynomial.mem_roots hW_ne, Polynomial.mem_roots hfd_ne,
      Polynomial.IsRoot.def, Polynomial.IsRoot.def]
    exact hz
  calc (Finset.univ.filter (fun z : K => W.eval z = 0 ∨ fd.eval z = 0)).card
      ≤ (W.roots.toFinset ∪ fd.roots.toFinset).card := Finset.card_le_card hsub
    _ ≤ W.roots.toFinset.card + fd.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ W.roots.card + fd.roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ W.natDegree + fd.natDegree :=
        Nat.add_le_add (Polynomial.card_roots' W) (Polynomial.card_roots' fd)
    _ ≤ e * n + n := by omega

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
subtracting `4 * m * (2 * e * m)` (at most `2 * q' ≤ 4 * m` maps of rank `≤ N ≤ 2 * e * m`)
leaves dimension at least `e`. -/
theorem caseA_subspace_dim_ge_e {m dimU : ℕ} (hm : 4 ≤ m) (hdim : m ^ 31 ≤ dimU) :
    m ^ 27 ≤ dimU - 4 * m * (2 * m ^ 27 * m) := by
  have h1 : 4 * m * (2 * m ^ 27 * m) + m ^ 27 = (8 * m ^ 2 + 1) * m ^ 27 := by ring
  have h2 : m ^ 31 = m ^ 4 * m ^ 27 := by ring
  have h3 : 8 * m ^ 2 + 1 ≤ m ^ 4 := by
    have hm2 : 16 ≤ m ^ 2 := by nlinarith
    nlinarith
  have h4 : (8 * m ^ 2 + 1) * m ^ 27 ≤ m ^ 4 * m ^ 27 := Nat.mul_le_mul_right _ h3
  omega

/-- Case B subspace dimension survival: with `e = m^27`, `dimU ≥ m^31`, and `m ≥ 4`,
subtracting `2 * e * m` (one map of rank `≤ N ≤ 2 * e * m`) leaves dimension at least `e`. -/
theorem caseB_subspace_dim_ge_e {m dimU : ℕ} (hm : 4 ≤ m) (hdim : m ^ 31 ≤ dimU) :
    m ^ 27 ≤ dimU - 2 * m ^ 27 * m := by
  have h1 : 2 * m ^ 27 * m + m ^ 27 = (2 * m + 1) * m ^ 27 := by ring
  have h2 : m ^ 31 = m ^ 4 * m ^ 27 := by ring
  have h3 : 2 * m + 1 ≤ m ^ 4 := by
    have hm2 : 16 ≤ m ^ 2 := by nlinarith
    nlinarith
  have h4 : (2 * m + 1) * m ^ 27 ≤ m ^ 4 * m ^ 27 := Nat.mul_le_mul_right _ h3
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

/-- Helper: any `[0, 1]`-weighted linear combination is bounded in absolute value by a
`{0, 1}`-subset sum. -/
private lemma abs_sum_unit_interval_le_finset {K : ℕ} (a c : Fin K → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∃ A : Finset (Fin K), |∑ i : Fin K, a i * c i| ≤ |∑ i ∈ A, c i| := by
  let Apos : Finset (Fin K) := Finset.univ.filter (fun i => 0 ≤ c i)
  let Aneg : Finset (Fin K) := Finset.univ.filter (fun i => c i < 0)
  have hle_pos : ∑ i : Fin K, a i * c i ≤ ∑ i ∈ Apos, c i := by
    have hsplit : ∑ i : Fin K, a i * c i =
        (∑ i ∈ Apos, a i * c i) + (∑ i ∈ Aneg, a i * c i) := by
      rw [← Finset.sum_union]
      · congr 1; ext i
        simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          true_iff]
        exact le_or_gt 0 (c i)
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 : 0 ≤ c i := (Finset.mem_filter.mp hi1).2
        have h2 : c i < 0 := (Finset.mem_filter.mp hi2).2
        linarith
    have h1 : ∑ i ∈ Apos, a i * c i ≤ ∑ i ∈ Apos, c i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hc : 0 ≤ c i := (Finset.mem_filter.mp hi).2
      nlinarith [ha1 i]
    have h2 : ∑ i ∈ Aneg, a i * c i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hc : c i < 0 := (Finset.mem_filter.mp hi).2
      nlinarith [ha0 i]
    linarith
  have hge_neg : ∑ i ∈ Aneg, c i ≤ ∑ i : Fin K, a i * c i := by
    have hsplit : ∑ i : Fin K, a i * c i =
        (∑ i ∈ Apos, a i * c i) + (∑ i ∈ Aneg, a i * c i) := by
      rw [← Finset.sum_union]
      · congr 1; ext i
        simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          true_iff]
        exact le_or_gt 0 (c i)
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 : 0 ≤ c i := (Finset.mem_filter.mp hi1).2
        have h2 : c i < 0 := (Finset.mem_filter.mp hi2).2
        linarith
    have h1 : 0 ≤ ∑ i ∈ Apos, a i * c i := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hc : 0 ≤ c i := (Finset.mem_filter.mp hi).2
      nlinarith [ha0 i]
    have h2 : ∑ i ∈ Aneg, c i ≤ ∑ i ∈ Aneg, a i * c i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hc : c i < 0 := (Finset.mem_filter.mp hi).2
      nlinarith [ha1 i]
    linarith
  by_cases hsign : 0 ≤ ∑ i : Fin K, a i * c i
  · refine ⟨Apos, ?_⟩
    rw [abs_of_nonneg hsign]
    exact hle_pos.trans (le_abs_self _)
  · refine ⟨Aneg, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hsign)]
    have hneg_le : -(∑ i : Fin K, a i * c i) ≤ -(∑ i ∈ Aneg, c i) := neg_le_neg hge_neg
    exact hneg_le.trans (neg_le_abs _)

/-- Cut-norm to `∞ → 1` norm conversion:
if `|∑_{i ∈ A, j ∈ B} M_{ij}| ≤ η * K^2` for all subsets `A, B ⊆ Fin K`, then
`|uᵀ M v| ≤ 4 * η * K^2` for all `u, v ∈ [-1, 1]^K`. -/
theorem cut_norm_to_infty_one_norm {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (η : ℝ)
    (hM_cut : ∀ A B : Finset (Fin K), |∑ i ∈ A, ∑ j ∈ B, M i j| ≤ η * (K : ℝ) ^ 2)
    (u v : Fin K → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j| ≤ 4 * η * (K : ℝ) ^ 2 := by
  let aPos : Fin K → ℝ := fun i => max (u i) 0
  let aNeg : Fin K → ℝ := fun i => max (-u i) 0
  let bPos : Fin K → ℝ := fun j => max (v j) 0
  let bNeg : Fin K → ℝ := fun j => max (-v j) 0
  have haPos0 : ∀ i, 0 ≤ aPos i := fun i => le_max_right _ _
  have haPos1 : ∀ i, aPos i ≤ 1 := fun i => max_le ((le_abs_self _).trans (hu i)) zero_le_one
  have haNeg0 : ∀ i, 0 ≤ aNeg i := fun i => le_max_right _ _
  have haNeg1 : ∀ i, aNeg i ≤ 1 := fun i => max_le ((neg_le_abs _).trans (hu i)) zero_le_one
  have hbPos0 : ∀ j, 0 ≤ bPos j := fun j => le_max_right _ _
  have hbPos1 : ∀ j, bPos j ≤ 1 := fun j => max_le ((le_abs_self _).trans (hv j)) zero_le_one
  have hbNeg0 : ∀ j, 0 ≤ bNeg j := fun j => le_max_right _ _
  have hbNeg1 : ∀ j, bNeg j ≤ 1 := fun j => max_le ((neg_le_abs _).trans (hv j)) zero_le_one
  have hquad : ∀ (a b : Fin K → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) → (∀ j, 0 ≤ b j) → (∀ j, b j ≤ 1) →
      |∑ i : Fin K, ∑ j : Fin K, a i * M i j * b j| ≤ η * (K : ℝ) ^ 2 := by
    intro a b ha0 ha1 hb0 hb1
    have hrew1 : (∑ i : Fin K, ∑ j : Fin K, a i * M i j * b j) =
        ∑ i : Fin K, a i * (∑ j : Fin K, M i j * b j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew1]
    obtain ⟨A, hA⟩ := abs_sum_unit_interval_le_finset a (fun i => ∑ j : Fin K, M i j * b j) ha0 ha1
    have hrew2 : (∑ i ∈ A, ∑ j : Fin K, M i j * b j) =
        ∑ j : Fin K, b j * (∑ i ∈ A, M i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew2] at hA
    obtain ⟨B, hB⟩ := abs_sum_unit_interval_le_finset b (fun j => ∑ i ∈ A, M i j) hb0 hb1
    have hrew3 : (∑ j ∈ B, ∑ i ∈ A, M i j) = ∑ i ∈ A, ∑ j ∈ B, M i j := Finset.sum_comm
    rw [hrew3] at hB
    exact hA.trans (hB.trans (hM_cut A B))
  have hdecomp :
      (∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j) =
      (∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bPos j) -
      (∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bNeg j) -
      (∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bPos j) +
      (∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bNeg j) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hui : u i = aPos i - aNeg i := by
      dsimp only [aPos, aNeg]
      by_cases h : 0 ≤ u i
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    have hvj : v j = bPos j - bNeg j := by
      dsimp only [bPos, bNeg]
      by_cases h : 0 ≤ v j
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    rw [hui, hvj]; ring
  rw [hdecomp]
  have h1 := hquad aPos bPos haPos0 haPos1 hbPos0 hbPos1
  have h2 := hquad aPos bNeg haPos0 haPos1 hbNeg0 hbNeg1
  have h3 := hquad aNeg bPos haNeg0 haNeg1 hbPos0 hbPos1
  have h4 := hquad aNeg bNeg haNeg0 haNeg1 hbNeg0 hbNeg1
  have htri : ∀ x1 x2 x3 x4 : ℝ,
      |x1 - x2 - x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
    intro x1 x2 x3 x4
    calc |x1 - x2 - x3 + x4|
        ≤ |x1 - x2 - x3| + |x4| := abs_add_le _ _
      _ ≤ (|x1 - x2| + |x3|) + |x4| := by gcongr; exact abs_sub _ _
      _ ≤ ((|x1| + |x2|) + |x3|) + |x4| := by gcongr; exact abs_sub _ _
      _ = |x1| + |x2| + |x3| + |x4| := by ring
  calc |(∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bPos j) -
        (∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bNeg j) -
        (∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bPos j) +
        (∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bNeg j)|
      ≤ |∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bPos j| +
        |∑ i : Fin K, ∑ j : Fin K, aPos i * M i j * bNeg j| +
        |∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bPos j| +
        |∑ i : Fin K, ∑ j : Fin K, aNeg i * M i j * bNeg j| := htri _ _ _ _
    _ ≤ 4 * η * (K : ℝ) ^ 2 := by linarith

/-- Grothendieck-free truncation splitting bound:
for any `K × K` matrix `M` with entries `|M i j| ≤ 1` and `∞ → 1` norm at most `4 * η * K^2`,
and any unit-ball vectors `x, y` (`‖x‖₂ ≤ 1`, `‖y‖₂ ≤ 1`) and threshold `τ > 0`,
splitting `x = x_big + x_small` and `y = y_big + y_small` at threshold `τ` gives
`|xᵀ M y| ≤ 2 * √K / τ + 4 * τ^2 * η * K^2`. -/
theorem cut_norm_truncation_split {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (η τ : ℝ)
    (hτ : 0 < τ)
    (hM_entry : ∀ i j, |M i j| ≤ 1)
    (hM_inf_one : ∀ u v : Fin K → ℝ, (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j| ≤ 4 * η * (K : ℝ) ^ 2)
    (x y : Fin K → ℝ)
    (hx : ∑ i : Fin K, (x i) ^ 2 ≤ 1)
    (hy : ∑ j : Fin K, (y j) ^ 2 ≤ 1) :
    |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j| ≤
      2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * η * (K : ℝ) ^ 2 := by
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
  -- Term 3: |x_smallᵀ M y_small| ≤ 4 * τ^2 * η * K^2
  have hT3 : |∑ i : Fin K, ∑ j : Fin K, x_small i * M i j * y_small j| ≤
      4 * τ ^ 2 * η * (K : ℝ) ^ 2 := by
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
    have hcut := hM_inf_one u v hu hv
    calc τ ^ 2 * |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j|
        ≤ τ ^ 2 * (4 * η * (K : ℝ) ^ 2) := by gcongr
      _ = 4 * τ ^ 2 * η * (K : ℝ) ^ 2 := by ring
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
    _ ≤ Real.sqrt (K : ℝ) / τ + Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * η * (K : ℝ) ^ 2 := by
        linarith
    _ = 2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * η * (K : ℝ) ^ 2 := by ring

/-- Grothendieck-free cut-norm to spectral-norm bound (Lemma 6.1):
from the exact cut-norm bound `|∑_{i ∈ A, j ∈ B} M_{ij}| ≤ 2 * δ * K^2` for all subsets
`A, B ⊆ Fin K` (which gives `∞ → 1` norm `≤ 8 * δ * K^2`), plugging
`τ = (2 * δ) ^ (-(1/3 : ℝ)) / √K` yields `|xᵀ M y| ≤ 6 * (2 * δ) ^ (1/3 : ℝ) * K`. -/
theorem cut_norm_to_spectral_norm {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (δ : ℝ)
    (hK : 0 < K) (hδ : 0 < δ)
    (hM_entry : ∀ i j, |M i j| ≤ 1)
    (hM_cut : ∀ A B : Finset (Fin K), |∑ i ∈ A, ∑ j ∈ B, M i j| ≤ 2 * δ * (K : ℝ) ^ 2)
    (x y : Fin K → ℝ)
    (hx : ∑ i : Fin K, (x i) ^ 2 ≤ 1)
    (hy : ∑ j : Fin K, (y j) ^ 2 ≤ 1) :
    |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j| ≤
      6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2δ_pos : (0 : ℝ) < 2 * δ := by positivity
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hM_inf_one : ∀ u v : Fin K → ℝ, (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |∑ i : Fin K, ∑ j : Fin K, u i * M i j * v j| ≤ 4 * (2 * δ) * (K : ℝ) ^ 2 :=
    cut_norm_to_infty_one_norm M (2 * δ) hM_cut
  let τ : ℝ := (2 * δ) ^ (-(1 / 3 : ℝ)) / Real.sqrt (K : ℝ)
  have hτ_pos : 0 < τ := div_pos (Real.rpow_pos_of_pos h2δ_pos _) hsqrtK_pos
  have hsplit := cut_norm_truncation_split M (2 * δ) τ hτ_pos hM_entry hM_inf_one x y hx hy
  have hterm1 : 2 * Real.sqrt (K : ℝ) / τ = 2 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
    dsimp only [τ]
    rw [div_div_eq_mul_div, mul_assoc, Real.mul_self_sqrt hK_pos.le,
      Real.rpow_neg h2δ_pos.le, div_inv_eq_mul]
    ring
  have hterm2 : 4 * τ ^ 2 * (2 * δ) * (K : ℝ) ^ 2 = 4 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hK_pos.le]
    have hrpow : ((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 * (2 * δ) = (2 * δ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((2 * δ) ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_mul h2δ_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (2 * δ)]
      rw [← Real.rpow_add h2δ_pos]
      norm_num
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    calc 4 * (((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 / (K : ℝ)) * (2 * δ) * (K : ℝ) ^ 2
        = 4 * (((2 * δ) ^ (-(1 / 3 : ℝ))) ^ 2 * (2 * δ)) * (K : ℝ) := by
          field_simp [hK_ne]
      _ = 4 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by rw [hrpow]
  calc |∑ i : Fin K, ∑ j : Fin K, x i * M i j * y j|
      ≤ 2 * Real.sqrt (K : ℝ) / τ + 4 * τ ^ 2 * (2 * δ) * (K : ℝ) ^ 2 := hsplit
    _ = 6 * (2 * δ) ^ ((1 : ℝ) / 3) * (K : ℝ) := by rw [hterm1, hterm2]; ring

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
