module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Depth-Shift Lower Bounds for Bounded-Depth Threshold Circuits Computing Inner Product

Formalization of the algebraic, combinatorial, probabilistic-budget, iterated depth-shift,
AM-GM gate-count, and Ramsey-barrier components of the paired subcube depth-shift paper.
-/

namespace ThrDepthShiftIp

open scoped BigOperators

/-! ## Section 1: Paired Restriction of `IP_n` and Linear Threshold Functions -/

/-- The inner product function `IP_n(x, y) = ∑ i, x_i * y_i` over `GF(2)`. -/
def ip2 {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

/-- Fixing all coordinates outside a paired subset `I` shifts `IP_n` by a pure constant
(zero affine terms). -/
theorem ip_paired_restriction {n : ℕ} (I : Finset (Fin n)) (a b x y : Fin n → ZMod 2)
    (h : ∀ j, j ∉ I → x j = a j ∧ y j = b j) :
    ip2 x y = (∑ i ∈ I, x i * y i) + (∑ j ∈ Iᶜ, a j * b j) := by
  unfold ip2
  rw [← Finset.sum_add_sum_compl I (fun i => x i * y i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hnot : j ∉ I := Finset.mem_compl.mp hj
  rcases h j hnot with ⟨hx, hy⟩
  rw [hx, hy]

/-- Under a paired restriction, `IP_n` reduces literally to `IP_|I|` or its complement `1 + IP_|I|`. -/
theorem ip_paired_restriction_const_shift {n : ℕ} (I : Finset (Fin n)) (a b x y : Fin n → ZMod 2)
    (h : ∀ j, j ∉ I → x j = a j ∧ y j = b j) :
    ip2 x y = (∑ i ∈ I, x i * y i) ∨ ip2 x y = (∑ i ∈ I, x i * y i) + 1 := by
  rw [ip_paired_restriction I a b x y h]
  set c : ZMod 2 := ∑ j ∈ Iᶜ, a j * b j
  have hc : c = 0 ∨ c = 1 := by
    match c with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hc with hc | hc <;> simp [hc]

/-- Fixing coordinates outside `S` of an arbitrary-real-weight linear threshold function yields
a linear threshold function on `S` with shifted threshold `θ - ∑ j ∈ Sᶜ, w j * c j`
(equivalently `θ + ∑ j ∈ Sᶜ, w j * c j` in the `θ + ∑ w_i z_i ≥ 0` bias convention). -/
theorem ltf_restriction_is_ltf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (w c z : ι → ℝ) (θ : ℝ)
    (hz : ∀ j, j ∉ S → z j = c j) :
    (∑ i : ι, w i * z i ≥ θ) ↔ (∑ i ∈ S, w i * z i ≥ θ - ∑ j ∈ Sᶜ, w j * c j) := by
  have hsum : ∑ i : ι, w i * z i = (∑ i ∈ S, w i * z i) + ∑ j ∈ Sᶜ, w j * c j := by
    rw [← Finset.sum_add_sum_compl S (fun i => w i * z i)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hz j (Finset.mem_compl.mp hj)]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Margin-based sign constancy: if `|ℓ(z') - ℓ(z)| ≤ |ℓ(z)| * Y` with `Y < 1` and `ℓ(z) ≠ 0`,
then `ℓ(z')` has the exact same sign as `ℓ(z)`. -/
theorem ltf_const_of_margin_bound {α : Type*} (ℓ : α → ℝ) (z z' : α) (Y : ℝ)
    (h0 : ℓ z ≠ 0) (hY : Y < 1) (hbound : |ℓ z' - ℓ z| ≤ |ℓ z| * Y) :
    0 < ℓ z' ↔ 0 < ℓ z := by
  have hpos : 0 < |ℓ z| := abs_pos.mpr h0
  have hstrict : |ℓ z' - ℓ z| < |ℓ z| := by
    calc |ℓ z' - ℓ z| ≤ |ℓ z| * Y := hbound
      _ < |ℓ z| * 1 := mul_lt_mul_of_pos_left hY hpos
      _ = |ℓ z| := mul_one _
  rcases lt_or_gt_of_ne h0 with hneg | hposz
  · have habs : |ℓ z| = -ℓ z := abs_of_neg hneg
    rw [habs] at hstrict
    have hlt : ℓ z' - ℓ z < -ℓ z := (abs_lt.mp hstrict).2
    constructor <;> intro h <;> linarith
  · have habs : |ℓ z| = ℓ z := abs_of_pos hposz
    rw [habs] at hstrict
    have hgt : -ℓ z < ℓ z' - ℓ z := (abs_lt.mp hstrict).1
    constructor <;> intro h <;> linarith

/-- Under the same margin bound `Y < 1`, the perturbed linear form stays nonzero with margin
at least `|ℓ(z)| * (1 - Y)`. -/
theorem ltf_margin_lower_bound {α : Type*} (ℓ : α → ℝ) (z z' : α) (Y : ℝ)
    (h0 : ℓ z ≠ 0) (hY : Y < 1) (hbound : |ℓ z' - ℓ z| ≤ |ℓ z| * Y) :
    |ℓ z| * (1 - Y) ≤ |ℓ z'| ∧ ℓ z' ≠ 0 := by
  have htri : |ℓ z| - |ℓ z' - ℓ z| ≤ |ℓ z'| := by
    have h1 : |ℓ z| ≤ |ℓ z'| + |ℓ z - ℓ z'| := by
      simpa [sub_add_cancel] using abs_add_le (ℓ z') (ℓ z - ℓ z')
    rw [abs_sub_comm] at h1
    linarith
  have hmargin : |ℓ z| * (1 - Y) ≤ |ℓ z'| := by linarith
  have hpos : 0 < |ℓ z| * (1 - Y) := mul_pos (abs_pos.mpr h0) (by linarith)
  exact ⟨hmargin, abs_pos.mp (lt_of_lt_of_le hpos hmargin)⟩

/-! ## Section 2: Paired Subcube Counting & Numerical Budget Lemmas -/

/-- The set of good pairs (neither `(i, false)` nor `(i, true)` lies in `B`) has size at least
`n - |B|`. -/
theorem good_pairs_card_ge {n : ℕ} (B : Finset (Fin n × Bool)) :
    n ≤ (Finset.univ.filter fun i : Fin n => (i, false) ∉ B ∧ (i, true) ∉ B).card + B.card := by
  let G := Finset.univ.filter (fun i : Fin n => (i, false) ∉ B ∧ (i, true) ∉ B)
  let bad := Finset.univ.filter (fun i : Fin n => (i, false) ∈ B ∨ (i, true) ∈ B)
  have hpart : G.card + bad.card = n := by
    have hdisj : Disjoint G bad := by
      rw [Finset.disjoint_filter]
      intro i _ hG hbad
      rcases hbad with h | h
      · exact hG.1 h
      · exact hG.2 h
    have hunion : G ∪ bad = Finset.univ := by
      ext i
      simp only [G, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hf : (i, false) ∈ B
      · exact Or.inr (Or.inl hf)
      · by_cases ht : (i, true) ∈ B
        · exact Or.inr (Or.inr ht)
        · exact Or.inl ⟨hf, ht⟩
    calc G.card + bad.card = (G ∪ bad).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
      _ = n := Fintype.card_fin n
  have hbad_le : bad.card ≤ B.card := by
    have hsub : bad ⊆ B.image Prod.fst := by
      intro i hi
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_image]
      rcases hi with hf | ht
      · exact ⟨(i, false), hf, rfl⟩
      · exact ⟨(i, true), ht, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  change n ≤ G.card + B.card
  omega

/-- If fewer than `n / 2` individual coordinates are non-candidate, strictly more than `n / 2`
matched pairs `(x_i, y_i)` survive intact. -/
theorem good_pairs_count {n : ℕ} (B : Finset (Fin n × Bool)) (hB : B.card < n / 2) :
    n / 2 < (Finset.univ.filter fun i : Fin n => (i, false) ∉ B ∧ (i, true) ∉ B).card := by
  have h := good_pairs_card_ge B
  omega

/-- Non-candidate coordinate budget: `18 * D + m * r₀ < N / 4` under the paper's parameter regime. -/
theorem non_candidate_budget (n N m k D r₀ : ℝ)
    (hN : N = 2 * n)
    (hn : 1000000 * m * k ≤ n)
    (hD : D ≤ 8721 * m * k)
    (hr : m * r₀ ≤ N / 16 + m)
    (hm : 1 ≤ m)
    (hk : 25 ≤ k) :
    18 * D + m * r₀ < N / 4 := by
  have hmk : 1 ≤ m * k := by nlinarith
  have hm_le : m ≤ m * k := by nlinarith
  nlinarith

/-- Partition size lower bound: each of `k` balanced parts of `n / 2` good pairs has size at least
`n / (4 * k)`. -/
theorem part_size_lower_bound (n k : ℕ) (hk : 1 ≤ k) (hn : 4 * k ≤ n) :
    (n : ℝ) / (4 * (k : ℝ)) ≤ (⌊(n : ℝ) / (2 * (k : ℝ))⌋ : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have h4k : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hfloor : (n : ℝ) / (2 * (k : ℝ)) - 1 < (⌊(n : ℝ) / (2 * (k : ℝ))⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have hhalf : (n : ℝ) / (4 * (k : ℝ)) ≤ (n : ℝ) / (2 * (k : ℝ)) - 1 := by
    have heq : (n : ℝ) / (2 * (k : ℝ)) - (n : ℝ) / (4 * (k : ℝ)) = (n : ℝ) / (4 * (k : ℝ)) := by
      ring
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (4 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  linarith

/-- Margin-share sum bound: `(8 * k / N) * ∑ j, y_j < 1 / 2` whenever
`∑ j, y_j ≤ (40 / 2400) * (N / k) * 3.5`. -/
theorem margin_share_sum_bound {ι : Type*} [Fintype ι] (y : ι → ℝ) (N k : ℝ)
    (hN : 0 < N) (hk : 0 < k)
    (hsum : ∑ j : ι, y j ≤ (40 / 2400 : ℝ) * (N / k) * (3.5 : ℝ)) :
    (8 * k / N) * (∑ j : ι, y j) < 1 / 2 := by
  have hpos : 0 < 8 * k / N := by positivity
  have hmul : (8 * k / N) * (∑ j : ι, y j) ≤ (8 * k / N) * ((40 / 2400 : ℝ) * (N / k) * (3.5 : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum hpos.le
  have hsimp : (8 * k / N) * ((40 / 2400 : ℝ) * (N / k) * (3.5 : ℝ)) = 7 / 15 := by
    field_simp
    norm_num
  linarith

/-- Elementary MGF inequalities used in the Chernoff bound:
(1) `2^u ≤ 1 + u` for all `u ∈ [0, 1]` (by convexity of `u ↦ 2^u`), and
(2) `1 + x ≤ exp(x)` for all `x : ℝ`. -/
theorem exp_two_pow_le :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → (2 : ℝ) ^ u ≤ 1 + u) ∧
    (∀ x : ℝ, 1 + x ≤ Real.exp x) := by
  refine ⟨fun u hu0 hu1 => ?_, fun x => by linarith [Real.add_one_le_exp x]⟩
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring : (1 - u) + u = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  linarith

/-- Chernoff base bound: `e^2 / 16 < 1 / 2`. -/
theorem chernoff_base_lt_half : Real.exp 2 / 16 < 1 / 2 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he : Real.exp 1 < 2.72 := by
    linarith [Real.exp_one_lt_d9]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [h2]
  nlinarith

/-- Union bound normalization: for `L = log₂(32 * m)` with `m ≥ 1`, `m * (1 / 2)^L = 1 / 32 < 1`. -/
theorem union_bound_lt_one (m : ℝ) (hm : 1 ≤ m) :
    m * (1 / 2 : ℝ) ^ (Real.logb 2 (32 * m)) = 1 / 32 ∧
    m * (1 / 2 : ℝ) ^ (Real.logb 2 (32 * m)) < 1 := by
  have h32m : 0 < 32 * m := by linarith
  have hpow : (1 / 2 : ℝ) ^ (Real.logb 2 (32 * m)) = (32 * m)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h32m]
  have heq : m * (1 / 2 : ℝ) ^ (Real.logb 2 (32 * m)) = 1 / 32 := by
    rw [hpow]
    field_simp
  exact ⟨heq, by linarith⟩

/-! ## Section 3: Iterated Depth-Shift & AM-GM Gate Lower Bounds -/

/-- Iterated paired-restriction product bound: if `(10^6)^r * (∏ M_j) * K > n`, then
`∏ M_j > n / ((10^6)^r * K)`. -/
theorem iterated_paired_bound {r : ℕ} (M : Fin r → ℝ) (K n : ℝ)
    (hK : 0 < K)
    (hgt : n < (10 ^ 6 : ℝ) ^ r * (∏ j : Fin r, M j) * K) :
    n / ((10 ^ 6 : ℝ) ^ r * K) < ∏ j : Fin r, M j := by
  have hden : 0 < (10 ^ 6 : ℝ) ^ r * K := by positivity
  rw [div_lt_iff₀ hden]
  linarith

/-- AM-GM gate lower bound: if `∏_{j=1}^r M_j > X` with `r ≥ 1`, `X > 0`, and `M_j > 0`, then
`∑_{j=1}^r M_j > r * X^(1/r)`. -/
theorem am_gm_gate_lower_bound {r : ℕ} (hr : 1 ≤ r) (M : Fin r → ℝ) (X : ℝ)
    (hX : 0 < X) (hM : ∀ j, 0 < M j) (hprod : X < ∏ j : Fin r, M j) :
    (r : ℝ) * X ^ (1 / (r : ℝ)) < ∑ j : Fin r, M j := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin r)), (0 : ℝ) ≤ 1 / (r : ℝ) := fun _ _ => by
    positivity
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin r)), (1 / (r : ℝ)) = 1 := by
    simp [Finset.sum_const, hrpos.ne']
  have hM_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin r)), 0 ≤ M j := fun j _ => (hM j).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin r))
    (fun _ => (1 / (r : ℝ))) M hw_nonneg hw_sum hM_nonneg
  have hprod_eq : ∏ j : Fin r, M j ^ (1 / (r : ℝ)) = (∏ j : Fin r, M j) ^ (1 / (r : ℝ)) := by
    have haux : ∀ s : Finset (Fin r),
        ∏ j ∈ s, M j ^ (1 / (r : ℝ)) = (∏ j ∈ s, M j) ^ (1 / (r : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hM a).le (Finset.prod_nonneg fun j _ => (hM j).le)]
    exact haux Finset.univ
  have hsum_eq : ∑ j : Fin r, (1 / (r : ℝ)) * M j = (1 / (r : ℝ)) * ∑ j : Fin r, M j := by
    rw [← Finset.mul_sum]
  rw [hprod_eq, hsum_eq] at hamgm
  have hpow_lt : X ^ (1 / (r : ℝ)) < (∏ j : Fin r, M j) ^ (1 / (r : ℝ)) :=
    Real.rpow_lt_rpow hX.le hprod (by positivity)
  have hlt : X ^ (1 / (r : ℝ)) < (1 / (r : ℝ)) * ∑ j : Fin r, M j :=
    lt_of_lt_of_le hpow_lt hamgm
  have hmul := mul_lt_mul_of_pos_left hlt hrpos
  calc (r : ℝ) * X ^ (1 / (r : ℝ))
      < (r : ℝ) * ((1 / (r : ℝ)) * ∑ j : Fin r, M j) := hmul
    _ = ∑ j : Fin r, M j := by field_simp

/-- Explicit depth-3 (`r = 1`) gate lower bound: if `10^6 * M₁ * K > n`, then
`M₁ > n / (10^6 * K)`. -/
theorem thr3_gate_lb_explicit (M₁ K n : ℝ) (hK : 0 < K)
    (hgt : n < (10 ^ 6 : ℝ) * M₁ * K) :
    n / ((10 ^ 6 : ℝ) * K) < M₁ := by
  have hden : 0 < (10 ^ 6 : ℝ) * K := by positivity
  rw [div_lt_iff₀ hden]
  linarith

/-- Subthreshold layer exponent bound: if `P ≤ n^(1 - ε)`, then
`n^ε / (10^6)^r ≤ n / ((10^6)^r * P)`. -/
theorem subthreshold_layer_exp (r : ℕ) (P n ε : ℝ) (hn : 0 < n) (hP : 0 < P)
    (hle : P ≤ n ^ (1 - ε)) :
    n ^ ε / (10 ^ 6 : ℝ) ^ r ≤ n / ((10 ^ 6 : ℝ) ^ r * P) := by
  have hc : (0 : ℝ) < (10 ^ 6 : ℝ) ^ r := by positivity
  have hden : 0 < (10 ^ 6 : ℝ) ^ r * P := by positivity
  rw [div_le_div_iff₀ hc hden]
  have hmul : n ^ ε * P ≤ n ^ ε * n ^ (1 - ε) :=
    mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hn ε).le
  have hpow : n ^ ε * n ^ (1 - ε) = n := by
    rw [← Real.rpow_add hn]
    have hexp : ε + (1 - ε) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hle' : n ^ ε * P ≤ n := by linarith
  have hmul2 := mul_le_mul_of_nonneg_right hle' hc.le
  linarith

/-! ## Section 4: Ramsey Barrier Sanity Check (Clique Off-Diagonal Rank ≤ 1) -/

/-- The all-ones matrix over `GF(2)` has rank at most `1`, explaining why monochromatic cliques
collapse the off-diagonal block `B_{A, B'}` to rank `1`. -/
theorem clique_offdiag_rank_le_one (a b : ℕ) :
    (Matrix.of (fun (_ : Fin a) (_ : Fin b) => (1 : ZMod 2))).rank ≤ 1 := by
  let M : Matrix (Fin a) (Fin b) (ZMod 2) := Matrix.of (fun _ _ => (1 : ZMod 2))
  let v : Fin a → ZMod 2 := fun _ => (1 : ZMod 2)
  let f : ZMod 2 →ₗ[ZMod 2] (Fin a → ZMod 2) :=
    { toFun := fun c => c • v
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ v
      map_smul' := fun r c => by simp [smul_smul] }
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range f := by
    rintro y ⟨x, rfl⟩
    refine ⟨∑ j : Fin b, x j, ?_⟩
    ext i
    simp [M, v, f, Matrix.mulVec, dotProduct]
  have hrank : M.rank ≤ Module.finrank (ZMod 2) (LinearMap.range f) := by
    simpa [Matrix.rank] using Submodule.finrank_mono hle
  calc M.rank ≤ Module.finrank (ZMod 2) (LinearMap.range f) := hrank
    _ ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_range_le f
    _ = 1 := Module.finrank_self (ZMod 2)

end ThrDepthShiftIp
