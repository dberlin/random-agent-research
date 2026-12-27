module

public import FormulaComposition.ConjunctionAndCorrelation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corank-Ball Inequalities and 6-Line Rank-Density Lemma

Machine-checked Lean 4.36 formalization of:
1. **Robust Corank-Ball Bessel / Cauchy–Schwarz Step (`2829e7db`)**:
   - Real lower bound `(s - √s) / 2 ≥ (s - 1) / 4` for all `s ≥ 0` (`sqrt_gap_lower_bound`).
   - Exact Walsh–Fourier character orthonormality on `{0,1}^r` (`walsh_orthogonality`),
     Bessel / Parseval inequality (`walsh_bessel`), Cauchy–Schwarz `L₁` bound
     `∑_{α ∈ S} |E[f χ_α]| ≤ √|S|` (`walsh_l1_le_sqrt`), and the robust corank-ball
     lower bound `(|S| - 1) / 4 ≤ ∑_{α ∈ S} (1 - |E[f χ_α]|) / 2` (`robust_corank_ball_bound`).
2. **Non-Linear Corank-Ball Counting Inequality (`f1ff47f2` Lemma A1)**:
   - For all `s : ℕ`, `s · min(1, 2^{1 - s}) ≤ 1` (`corank_ball_weight_bound`).
   - Bipartite double-counting upper bound (`corank_ball_double_counting`) and
     contradiction (`corank_ball_double_counting_contradiction`).
3. **6-Line Rank-Density Lemma (`565d2e87`)**:
   - For any `E : Finset (Fin k → Fin N)`, defining `rank_{𝔽₂}(E)` as the `𝔽₂`-dimension
     of the span of block-indicator vectors `v(x) ∈ (Fin k × Fin N → ZMod 2)`,
     there exist `p : Fin k → ℕ` with `∑ p_j = k N - rank_{𝔽₂}(E)` and
     `|E| ≤ ∏_{j=1}^k (N - p_j + 1)` (`rank_density_product_bound`).
   - AM-GM consequence: `k^k |E| ≤ (rank_{𝔽₂}(E) + k)^k` (`rank_density_amgm_nat`)
     and `|E|^{1/k} ≤ (rank_{𝔽₂}(E) + k) / k` (`rank_density_amgm_real`).
-/

namespace FormulaComposition

open scoped BigOperators

/-! ## 1. Robust Corank-Ball Bessel / Cauchy–Schwarz Step (`2829e7db`) -/

/-- Elementary algebraic lower bound: for all `s ≥ 0`, `(s - √s) / 2 ≥ (s - 1) / 4`. -/
theorem sqrt_gap_lower_bound (s : ℝ) (hs : 0 ≤ s) :
    (s - 1) / 4 ≤ (s - Real.sqrt s) / 2 := by
  have hsq : 0 ≤ (Real.sqrt s - 1) ^ 2 := sq_nonneg _
  have hr : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs
  nlinarith

/-- Walsh–Fourier character `χ_α(a) = ∏_{i : Fin r} (if α i then (-1)^{a i} else 1)`. -/
def walshChar {r : ℕ} (α a : Fin r → Bool) : ℝ :=
  ∏ i : Fin r, if α i then boolSign (a i) else 1

theorem walshChar_mul {r : ℕ} (α β a : Fin r → Bool) :
    walshChar α a * walshChar β a = walshChar (fun i => xor (α i) (β i)) a := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h1 : α i <;> cases h2 : β i <;> cases a i <;> simp [h1, h2, boolSign]

/-- **Walsh–Fourier Orthonormality** on `{0,1}^r`:
`E_{a ∈ {0,1}^r} [χ_α(a) · χ_β(a)] = if α = β then 1 else 0`. -/
theorem walsh_orthogonality {r : ℕ} (α β : Fin r → Bool) :
    expUnif (fun a : Fin r → Bool => walshChar α a * walshChar β a) =
      if α = β then 1 else 0 := by
  unfold expUnif
  simp_rw [walshChar_mul]
  have hcard : (Fintype.card (Fin r → Bool) : ℝ) = (2 : ℝ) ^ r := by
    simp
  rw [hcard]
  have hsum : (∑ a : Fin r → Bool, walshChar (fun i => xor (α i) (β i)) a) =
      ∏ i : Fin r, ∑ b : Bool, (if xor (α i) (β i) then boolSign b else (1 : ℝ)) := by
    unfold walshChar
    exact (Fintype.prod_sum (fun i b => if xor (α i) (β i) then boolSign b else (1 : ℝ))).symm
  rw [hsum]
  by_cases h : α = β
  · subst h
    have hprod : (∏ i : Fin r, ∑ b : Bool, (if xor (α i) (α i) then boolSign b else (1 : ℝ))) =
        (2 : ℝ) ^ r := by
      simp
    simp only [hprod, ite_true]
    exact div_self (by positivity)
  · simp only [h, ite_false]
    have hex : ∃ i : Fin r, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∑ b : Bool, (if xor (α i₀) (β i₀) then boolSign b else (1 : ℝ)) = 0 := by
      cases h1 : α i₀ <;> cases h2 : β i₀ <;> simp_all [boolSign]
    have hprod0 : (∏ i : Fin r, ∑ b : Bool, (if xor (α i) (β i) then boolSign b else (1 : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [hprod0, zero_div]

/-- **Bessel's Inequality** for Walsh–Fourier characters on `{0,1}^r`:
for any `f : (Fin r → Bool) → ℝ` and any subset `S` of characters,
`∑_{α ∈ S} (E[f · χ_α])^2 ≤ E[f^2]`. -/
theorem walsh_bessel {r : ℕ} (f : (Fin r → Bool) → ℝ) (S : Finset (Fin r → Bool)) :
    ∑ α ∈ S, (expUnif (fun a => f a * walshChar α a)) ^ 2 ≤
      expUnif (fun a => (f a) ^ 2) := by
  let c : (Fin r → Bool) → ℝ := fun α => expUnif (fun a => f a * walshChar α a)
  have hnonneg : 0 ≤ expUnif (fun a => (f a - ∑ α ∈ S, c α * walshChar α a) ^ 2) := by
    unfold expUnif
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hexp : expUnif (fun a => (f a - ∑ α ∈ S, c α * walshChar α a) ^ 2) =
      expUnif (fun a => (f a) ^ 2) - ∑ α ∈ S, (c α) ^ 2 := by
    have hpt : ∀ a, (f a - ∑ α ∈ S, c α * walshChar α a) ^ 2 =
        (f a) ^ 2 - 2 * ∑ α ∈ S, c α * (f a * walshChar α a) +
          ∑ α ∈ S, ∑ β ∈ S, (c α * c β) * (walshChar α a * walshChar β a) := by
      intro a
      rw [sub_sq]
      have h1 : 2 * f a * ∑ α ∈ S, c α * walshChar α a =
          2 * ∑ α ∈ S, c α * (f a * walshChar α a) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      have h2 : (∑ α ∈ S, c α * walshChar α a) ^ 2 =
          ∑ α ∈ S, ∑ β ∈ S, (c α * c β) * (walshChar α a * walshChar β a) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [h1, h2]
    have hlin1 : expUnif (fun a => ∑ α ∈ S, c α * (f a * walshChar α a)) =
        ∑ α ∈ S, (c α) ^ 2 := by
      unfold expUnif
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc, sq]
      rfl
    have hlin2 : expUnif (fun a => ∑ α ∈ S, ∑ β ∈ S,
          (c α * c β) * (walshChar α a * walshChar β a)) =
        ∑ α ∈ S, (c α) ^ 2 := by
      have hswap : expUnif (fun a => ∑ α ∈ S, ∑ β ∈ S,
            (c α * c β) * (walshChar α a * walshChar β a)) =
          ∑ α ∈ S, ∑ β ∈ S, (c α * c β) *
            expUnif (fun a => walshChar α a * walshChar β a) := by
        unfold expUnif
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hswap]
      refine Finset.sum_congr rfl fun α hα => ?_
      simp_rw [walsh_orthogonality]
      simp [hα, sq]
    have havg : expUnif (fun a => (f a - ∑ α ∈ S, c α * walshChar α a) ^ 2) =
        expUnif (fun a => (f a) ^ 2) -
          2 * expUnif (fun a => ∑ α ∈ S, c α * (f a * walshChar α a)) +
          expUnif (fun a => ∑ α ∈ S, ∑ β ∈ S,
            (c α * c β) * (walshChar α a * walshChar β a)) := by
      unfold expUnif
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [havg, hlin1, hlin2]
    ring
  linarith

/-- **Cauchy–Schwarz + Bessel `L₁` Bound** for `{±1}`-valued functions on `{0,1}^r`:
if `(f a)^2 = 1` for all `a`, then `∑_{α ∈ S} |E[f · χ_α]| ≤ √|S|`. -/
theorem walsh_l1_le_sqrt {r : ℕ} (f : (Fin r → Bool) → ℝ)
    (hf : ∀ a, (f a) ^ 2 = 1) (S : Finset (Fin r → Bool)) :
    ∑ α ∈ S, |expUnif (fun a => f a * walshChar α a)| ≤ Real.sqrt (S.card : ℝ) := by
  have hcs := finset_cauchy_schwarz S (fun _ => (1 : ℝ))
    (fun α => |expUnif (fun a => f a * walshChar α a)|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hbessel := walsh_bessel f S
  have hnorm : expUnif (fun a => (f a) ^ 2) = 1 := by
    unfold expUnif
    simp_rw [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))
  rw [hnorm] at hbessel
  have hsq : (∑ α ∈ S, |expUnif (fun a => f a * walshChar α a)|) ^ 2 ≤ (S.card : ℝ) := by
    calc (∑ α ∈ S, |expUnif (fun a => f a * walshChar α a)|) ^ 2
        ≤ (S.card : ℝ) * ∑ α ∈ S, (expUnif (fun a => f a * walshChar α a)) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hbessel (Nat.cast_nonneg _)
      _ = (S.card : ℝ) := mul_one _
  have hsum_nn : 0 ≤ ∑ α ∈ S, |expUnif (fun a => f a * walshChar α a)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  exact Real.sqrt_le_sqrt hsq

/-- **Robust Corank-Ball Lower Bound (`2829e7db`)**:
For any `{±1}`-valued function `f` on `{0,1}^r` and any set `S` of Walsh characters,
`(|S| - 1) / 4 ≤ ∑_{α ∈ S} (1 - |E[f · χ_α]|) / 2`. -/
theorem robust_corank_ball_bound {r : ℕ} (f : (Fin r → Bool) → ℝ)
    (hf : ∀ a, (f a) ^ 2 = 1) (S : Finset (Fin r → Bool)) :
    ((S.card : ℝ) - 1) / 4 ≤
      ∑ α ∈ S, (1 - |expUnif (fun a => f a * walshChar α a)|) / 2 := by
  have h1 := sqrt_gap_lower_bound (S.card : ℝ) (Nat.cast_nonneg _)
  have h2 := walsh_l1_le_sqrt f hf S
  have hsum : ∑ α ∈ S, (1 - |expUnif (fun a => f a * walshChar α a)|) / 2 =
      ((S.card : ℝ) - ∑ α ∈ S, |expUnif (fun a => f a * walshChar α a)|) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  linarith

/-! ## 2. Non-Linear Corank-Ball Counting Inequality (`f1ff47f2` Lemma A1) -/

private theorem two_mul_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have h1 := ih (by omega)
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [pow_succ]; omega

/-- **Non-Linear Corank-Ball Counting Inequality (`f1ff47f2` Lemma A1)**:
For all `s : ℕ`, `s · min(1, 2^{1 - s}) ≤ 1`. -/
theorem corank_ball_weight_bound (s : ℕ) :
    (s : ℝ) * min 1 ((2 : ℝ) ^ (1 - (s : ℤ))) ≤ 1 := by
  cases s with
  | zero => simp
  | succ k =>
    have hpow : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) = 2 / (2 : ℝ) ^ (k + 1) := by
      have hexp : (1 - ((k + 1 : ℕ) : ℤ)) = (1 : ℤ) + (-((k + 1 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hle : ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ))) ≤ 1 := by
      rw [hpow, mul_div_assoc', div_le_one (by positivity)]
      have hnat : 2 * (k + 1) ≤ 2 ^ (k + 1) := two_mul_le_two_pow (k + 1) (by omega)
      have hcast : ((2 * (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast ⊢
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)) hle

/-- **Bipartite Double-Counting Upper Bound (`f1ff47f2` Lemma A1)**:
If each `x ∈ U` is covered by `deg(x) = |{b ∈ B | R x b}|` balls and has weight
`w(x) ≤ min(1, 2^{1 - deg(x)})`, then `∑_{b ∈ B} ∑_{x ∈ U, R x b} w(x) ≤ |U|`. -/
theorem corank_ball_double_counting {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (w : α → ℝ)
    (hw : ∀ x ∈ U, w x ≤ min 1 ((2 : ℝ) ^ (1 - ((B.filter (fun b => R x b)).card : ℤ)))) :
    ∑ b ∈ B, ∑ x ∈ U.filter (fun x => R x b), w x ≤ (U.card : ℝ) := by
  have hswap : ∑ b ∈ B, ∑ x ∈ U.filter (fun x => R x b), w x =
      ∑ x ∈ U, ((B.filter (fun b => R x b)).card : ℝ) * w x := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  calc ∑ x ∈ U, ((B.filter (fun b => R x b)).card : ℝ) * w x
      ≤ ∑ x ∈ U, ((B.filter (fun b => R x b)).card : ℝ) *
          min 1 ((2 : ℝ) ^ (1 - ((B.filter (fun b => R x b)).card : ℤ))) :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hw x hx) (Nat.cast_nonneg _)
    _ ≤ ∑ _x ∈ U, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => corank_ball_weight_bound _
    _ = (U.card : ℝ) := by simp

/-- **Double-Counting Contradiction (`f1ff47f2` Lemma A1)**:
No covering family can achieve total weighted mass strictly exceeding `|U|`. -/
theorem corank_ball_double_counting_contradiction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (w : α → ℝ)
    (hw : ∀ x ∈ U, w x ≤ min 1 ((2 : ℝ) ^ (1 - ((B.filter (fun b => R x b)).card : ℤ))))
    (hgt : (U.card : ℝ) < ∑ b ∈ B, ∑ x ∈ U.filter (fun x => R x b), w x) :
    False :=
  not_lt.mpr (corank_ball_double_counting U B R w hw) hgt

/-! ## 3. 6-Line Rank-Density Lemma (`565d2e87`) -/

/-- Block-indicator vector `v(x) ∈ (Fin k × Fin N → ZMod 2)` for a tuple `x : Fin k → Fin N`:
has a `1` at `(j, x j)` for each `j : Fin k` and `0` elsewhere. -/
def blockIndicator {k N : ℕ} (x : Fin k → Fin N) : Fin k × Fin N → ZMod 2 :=
  fun p => if p.2 = x p.1 then 1 else 0

/-- The `𝔽₂`-linear span of `{v(x) | x ∈ E}` in `𝔽₂^{k × N}`. -/
def tupleSpan {k N : ℕ} (E : Finset (Fin k → Fin N)) :
    Submodule (ZMod 2) (Fin k × Fin N → ZMod 2) :=
  Submodule.span (ZMod 2) (blockIndicator '' (E : Set (Fin k → Fin N)))

/-- The `𝔽₂`-rank of a tuple set `E ⊆ (Fin k → Fin N)`. -/
noncomputable def rankF2 {k N : ℕ} (E : Finset (Fin k → Fin N)) : ℕ :=
  Module.finrank (ZMod 2) (tupleSpan E)

/-- Standard dot product on `ι → ZMod 2`. -/
def dotF2 {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) : ZMod 2 :=
  ∑ i : ι, u i * v i

/-- Orthogonal complement of a subspace `W ⊆ (ι → ZMod 2)` under the standard dot product. -/
def orthoF2 {ι : Type*} [Fintype ι] (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {u | ∀ w ∈ W, dotF2 u w = 0}
  add_mem' {u₁ u₂} h₁ h₂ w hw := by
    show dotF2 (u₁ + u₂) w = 0
    have hadd : dotF2 (u₁ + u₂) w = dotF2 u₁ w + dotF2 u₂ w := by
      simp only [dotF2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, h₁ w hw, h₂ w hw, add_zero]
  zero_mem' w _ := by simp [dotF2]
  smul_mem' c {u} hu w hw := by
    show dotF2 (c • u) w = 0
    have hsmul : dotF2 (c • u) w = c * dotF2 u w := by
      simp only [dotF2, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsmul, hu w hw, mul_zero]

/-- Dimension of the orthogonal complement: `finrank W + finrank (orthoF2 W) = Fintype.card ι`. -/
private theorem finrank_add_finrank_orthoF2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (orthoF2 W) = Fintype.card ι := by
  -- Define the linear map Φ : (ι → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2)
  -- via Φ(u)(w) = dotF2 u w. Its kernel is orthoF2 W, and it is surjective because
  -- every linear functional on W extends to (ι → ZMod 2) and is represented by a vector.
  let Φ : (ι → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun u =>
        { toFun := fun w => dotF2 u w.1
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, dotF2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [SetLike.val_smul, dotF2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun u₁ u₂ => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotF2, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, dotF2,
          Pi.smul_apply, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hker : LinearMap.ker Φ = orthoF2 W := by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  have hsurj : Function.Surjective Φ := by
    intro φ
    -- Extend φ : W →ₗ ZMod 2 to ψ : (ι → ZMod 2) →ₗ ZMod 2 via a complement of W
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let ψ : (ι → ZMod 2) →ₗ[ZMod 2] W := W.projectionOnto W' hW'
    let extφ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp ψ
    refine ⟨fun i => extφ (Pi.single i 1), ?_⟩
    ext ⟨w, hw⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dotF2]
    have hw_eq : w = ∑ i : ι, w i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hval : extφ w = ∑ i : ι, extφ (Pi.single i 1) * w i := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hval]
    show φ (W.projectionOnto W' hW' (⟨w, hw⟩ : W)) = φ ⟨w, hw⟩
    rw [Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩]
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := (LinearMap.ker Φ).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq Φ.quotKerEquivRange, hrange, hker, finrank_top,
    Subspace.dual_finrank_eq, Module.finrank_pi_fintype] at hrn
  rw [Finset.sum_congr rfl (fun _ _ => Module.finrank_self (ZMod 2)),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrn
  exact hrn

/-- Subspace of vectors in `orthoF2 (tupleSpan E)` vanishing on all blocks `< t`. -/
private def tailOrtho {k N : ℕ} (E : Finset (Fin k → Fin N)) (t : ℕ) :
    Submodule (ZMod 2) (Fin k × Fin N → ZMod 2) where
  carrier := {u | u ∈ orthoF2 (tupleSpan E) ∧ ∀ j : Fin k, j.1 < t → ∀ a : Fin N, u (j, a) = 0}
  add_mem' {u₁ u₂} h₁ h₂ :=
    ⟨(orthoF2 (tupleSpan E)).add_mem h₁.1 h₂.1, fun j hj a => by
      simp [h₁.2 j hj a, h₂.2 j hj a]⟩
  zero_mem' := ⟨(orthoF2 (tupleSpan E)).zero_mem, fun _ _ _ => rfl⟩
  smul_mem' c {u} hu :=
    ⟨(orthoF2 (tupleSpan E)).smul_mem c hu.1, fun j hj a => by
      simp [hu.2 j hj a]⟩

/-- Projection of `tailOrtho E j.1` onto block `j`. -/
private def blockProj {k N : ℕ} (E : Finset (Fin k → Fin N)) (j : Fin k) :
    tailOrtho E j.1 →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun u a := u.1 (j, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_tailOrtho_step {k N : ℕ} (E : Finset (Fin k → Fin N)) (j : Fin k) :
    Module.finrank (ZMod 2) (LinearMap.range (blockProj E j)) +
      Module.finrank (ZMod 2) (tailOrtho E (j.1 + 1)) =
      Module.finrank (ZMod 2) (tailOrtho E j.1) := by
  have hrn := (LinearMap.ker (blockProj E j)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (blockProj E j).quotKerEquivRange] at hrn
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (blockProj E j)) =
      Module.finrank (ZMod 2) (tailOrtho E (j.1 + 1)) := by
    let e : LinearMap.ker (blockProj E j) ≃ₗ[ZMod 2] tailOrtho E (j.1 + 1) :=
      { toFun := fun ⟨⟨u, hu⟩, hker⟩ =>
          ⟨u, hu.1, fun j' hj' a => by
            by_cases hlt : j'.1 < j.1
            · exact hu.2 j' hlt a
            · have heq : j' = j := Fin.ext (by omega)
              subst heq
              exact congr_fun hker a⟩
        invFun := fun ⟨u, hu⟩ =>
          ⟨⟨u, hu.1, fun j' hj' a => hu.2 j' (by omega) a⟩,
            funext fun a => hu.2 j (by omega) a⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [← hker_eq]
  exact hrn

/-- Fiber cardinality bound at coordinate `j`: for any fixed suffix `(y_{j+1}, ..., y_{k-1})`,
the set of values `a ∈ Fin N` appearing at coordinate `j` among `x ∈ E` matching the suffix
has cardinality at most `N - finrank (range (blockProj E j)) + 1`. -/
private theorem fiber_card_le {k N : ℕ} (E : Finset (Fin k → Fin N)) (j : Fin k)
    (T : Finset (Fin N))
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ u : tailOrtho E j.1, u.1 (j, a) = u.1 (j, b)) :
    T.card ≤ N - Module.finrank (ZMod 2) (LinearMap.range (blockProj E j)) + 1 := by
  by_cases hempty : T = ∅
  · subst hempty; simp
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let T' := T.erase a₀
    let U := LinearMap.range (blockProj E j)
    -- Every difference vector e_a - e_{a₀} for a ∈ T' lies in orthoF2 U
    let f : T' → orthoF2 U := fun ⟨a, ha⟩ =>
      ⟨Pi.single a (1 : ZMod 2) - Pi.single a₀ (1 : ZMod 2), by
        rintro v ⟨u, rfl⟩
        simp only [dotF2, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have heq := hT a (Finset.mem_of_mem_erase ha) a₀ ha₀ u
        change u.1 (j, a) - u.1 (j, a₀) = 0
        rw [heq, sub_self]⟩
    have hli : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨a, ha⟩
      have ha_ne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
      have hcoord := congr_fun (congr_arg Subtype.val hc) a
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, f, Pi.sub_apply, Pi.single_apply] at hcoord
      have hterm : ∀ x : T',
          c x * ((if a = x.1 then (1 : ZMod 2) else 0) - if a = a₀ then 1 else 0) =
            if x = ⟨a, ha⟩ then c ⟨a, ha⟩ else 0 := by
        intro x
        simp only [ha_ne, ite_false, sub_zero]
        by_cases hx : x = ⟨a, ha⟩
        · subst hx; simp
        · have hne : a ≠ x.1 := fun h => hx (Subtype.ext h.symm)
          simp [hx, hne]
      simp_rw [hterm] at hcoord
      simpa using hcoord
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    have hortho := finrank_add_finrank_orthoF2 U
    rw [Fintype.card_fin] at hortho
    have hcard_erase : T'.card + 1 = T.card := by
      have := Finset.card_erase_add_one ha₀
      exact this
    dsimp only [U] at hortho hle
    omega

/-- Fiber-counting product bound on a finite subset of `Fin k → Fin N`. -/
private theorem finset_pi_card_le_prod {k N : ℕ}
    (E : Finset (Fin k → Fin N)) (bound : Fin k → ℕ)
    (hbound : ∀ (j : Fin k) (y : Fin k → Fin N),
      (Finset.univ.filter fun a : Fin N =>
        ∃ x ∈ E, x j = a ∧ ∀ l : Fin k, j < l → x l = y l).card ≤ bound j) :
    E.card ≤ ∏ j : Fin k, bound j := by
  -- Prove by induction on m ≤ k for projections of E onto coordinates ≥ k - m
  suffices h : ∀ m (hm : m ≤ k),
      (E.image (fun x : Fin k → Fin N => fun i : Fin m => x ⟨k - m + i.1, by omega⟩)).card ≤
        ∏ i : Fin m, bound ⟨k - m + i.1, by omega⟩ by
    have hfull := h k (le_refl k)
    have hinj : Function.Injective (fun x : Fin k → Fin N => fun i : Fin k => x ⟨k - k + i.1, by omega⟩) := by
      intro x₁ x₂ hxeq
      funext i
      have := congr_fun hxeq i
      simpa using this
    rw [Finset.card_image_of_injective E hinj] at hfull
    convert hfull using 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; exact Fin.ext (by simp)
  intro m
  induction m with
  | zero =>
    intro _
    have hle1 : (E.image (fun x : Fin k → Fin N =>
        fun i : Fin 0 => x ⟨k - 0 + i.1, by omega⟩)).card ≤ 1 := by
      calc _ ≤ Fintype.card (Fin 0 → Fin N) := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1
  | succ m ih =>
    intro hm
    let projS : (Fin k → Fin N) → (Fin (m + 1) → Fin N) :=
      fun x i => x ⟨k - (m + 1) + i.1, by omega⟩
    let projM : (Fin k → Fin N) → (Fin m → Fin N) :=
      fun x i => x ⟨k - m + i.1, by omega⟩
    let tail : (Fin (m + 1) → Fin N) → (Fin m → Fin N) :=
      fun z i => z i.succ
    have htail_comp : ∀ x, tail (projS x) = projM x := by
      intro x; funext i
      simp only [tail, projS, projM, Fin.val_succ]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hfib_le : ∀ w ∈ E.image projM,
        ((E.image projS).filter (fun z => tail z = w)).card ≤ bound ⟨k - (m + 1), by omega⟩ := by
      intro w hw
      obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.mp hw
      have hcard_le : ((E.image projS).filter (fun z => tail z = projM y)).card ≤
          (Finset.univ.filter fun a : Fin N =>
            ∃ x ∈ E, x ⟨k - (m + 1), by omega⟩ = a ∧
              ∀ l : Fin k, ⟨k - (m + 1), by omega⟩ < l → x l = y l).card := by
        refine Finset.card_le_card_of_injOn (fun z => z ⟨0, Nat.zero_lt_succ m⟩) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and] at hz ⊢
          obtain ⟨⟨x, hxE, rfl⟩, htail⟩ := hz
          refine ⟨x, hxE, ?_, ?_⟩
          · simp [projS]
          · intro l hl
            have hl_ge : k - m ≤ l.1 := by
              change k - (m + 1) < l.1 at hl; omega
            let i : Fin m := ⟨l.1 - (k - m), by omega⟩
            have hi := congr_fun htail i
            simp only [tail, projS, projM, Fin.val_succ, i] at hi
            have heq1 : (⟨k - (m + 1) + (l.1 - (k - m) + 1), by omega⟩ : Fin k) = l :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨k - m + (l.1 - (k - m)), by omega⟩ : Fin k) = l :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2] at hi
            exact hi
        · intro z₁ hz₁ z₂ hz₂ h0
          simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          funext i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j =>
            have h1 := congr_fun hz₁.2 j
            have h2 := congr_fun hz₂.2 j
            exact h1.trans h2.symm
      exact le_trans hcard_le (hbound ⟨k - (m + 1), by omega⟩ y)
    have hpart : (E.image projS).card =
        ∑ w ∈ E.image projM, ((E.image projS).filter (fun z => tail z = w)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨projM x, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, htail_comp x⟩
        · rintro ⟨_, _, hz, _⟩; exact hz
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_filter] at hz₁ hz₂
        exact hne (hz₁.2.symm.trans hz₂.2)
    rw [hpart]
    calc ∑ w ∈ E.image projM, ((E.image projS).filter (fun z => tail z = w)).card
        ≤ ∑ _w ∈ E.image projM, bound ⟨k - (m + 1), by omega⟩ := Finset.sum_le_sum hfib_le
      _ = (E.image projM).card * bound ⟨k - (m + 1), by omega⟩ := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (∏ i : Fin m, bound ⟨k - m + i.1, by omega⟩) * bound ⟨k - (m + 1), by omega⟩ :=
          Nat.mul_le_mul_right _ (ih (by omega))
      _ = ∏ i : Fin (m + 1), bound ⟨k - (m + 1) + i.1, by omega⟩ := by
          rw [Fin.prod_univ_succ, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; exact Fin.ext (by simp; omega)

/-- **6-Line Rank-Density Product Bound (`565d2e87`)**:
For any `E : Finset (Fin k → Fin N)`, there exist `p : Fin k → ℕ` such that
`∑ j, p j = k * N - rankF2 E`, `∀ j, p j ≤ N`, and `E.card ≤ ∏ j, (N - p j + 1)`. -/
theorem rank_density_product_bound {k N : ℕ} (E : Finset (Fin k → Fin N)) :
    ∃ p : Fin k → ℕ,
      (∀ j, p j ≤ N) ∧
      (∑ j : Fin k, p j) + rankF2 E = k * N ∧
      E.card ≤ ∏ j : Fin k, (N - p j + 1) := by
  let p : Fin k → ℕ := fun j => Module.finrank (ZMod 2) (LinearMap.range (blockProj E j))
  refine ⟨p, ?_, ?_, ?_⟩
  · intro j
    have hle := Submodule.finrank_le (LinearMap.range (blockProj E j))
    simpa [Module.finrank_pi_fintype] using hle
  · -- Telescope ∑ p_j = finrank (tailOrtho E 0) - finrank (tailOrtho E k) = k * N - rankF2 E
    have htele : ∀ m (hm : m ≤ k),
        (∑ i : Fin m, p ⟨i.1, by omega⟩) + Module.finrank (ZMod 2) (tailOrtho E m) =
          Module.finrank (ZMod 2) (tailOrtho E 0) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc, add_assoc]
        have hstep := finrank_tailOrtho_step E ⟨m, hm⟩
        change (∑ i : Fin m, p ⟨i.1, by omega⟩) +
            (p ⟨m, hm⟩ + Module.finrank (ZMod 2) (tailOrtho E (m + 1))) = _
        rw [hstep]
        exact ih (by omega)
    have hfull := htele k (le_refl k)
    have htop0 : Module.finrank (ZMod 2) (tailOrtho E 0) =
        Module.finrank (ZMod 2) (orthoF2 (tupleSpan E)) := by
      let e : tailOrtho E 0 ≃ₗ[ZMod 2] orthoF2 (tupleSpan E) :=
        { toFun := fun ⟨u, hu⟩ => ⟨u, hu.1⟩
          invFun := fun ⟨u, hu⟩ => ⟨u, hu, fun _ hj => by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hbotk : Module.finrank (ZMod 2) (tailOrtho E k) = 0 := by
      have hsub : tailOrtho E k = ⊥ := by
        ext u
        simp only [Submodule.mem_bot]
        constructor
        · intro hu; ext ⟨j, a⟩; exact hu.2 j j.2 a
        · rintro rfl; exact (tailOrtho E k).zero_mem
      rw [hsub, finrank_bot]
    have hortho := finrank_add_finrank_orthoF2 (tupleSpan E)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hortho
    have hsum_eq : (∑ i : Fin k, p ⟨i.1, i.2⟩) = ∑ j : Fin k, p j :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum_eq, htop0, hbotk, add_zero] at hfull
    unfold rankF2
    omega
  · -- Apply fiber_card_le and finset_pi_card_le_prod
    refine finset_pi_card_le_prod E (fun j => N - p j + 1) fun j y => ?_
    refine fiber_card_le E j _ fun a ha b hb u => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨xa, hxaE, hxa_j, hxa_tail⟩ := ha
    obtain ⟨xb, hxbE, hxb_j, hxb_tail⟩ := hb
    have hdot : ∀ x ∈ E, dotF2 u.1 (blockIndicator x) = 0 := fun x hx =>
      u.2.1 (blockIndicator x) (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hdot_eval : ∀ x : Fin k → Fin N,
        dotF2 u.1 (blockIndicator x) = ∑ l : Fin k, u.1 (l, x l) := by
      intro x
      unfold dotF2 blockIndicator
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [mul_ite, Finset.sum_ite_eq']
    have ha0 := hdot xa hxaE
    have hb0 := hdot xb hxbE
    rw [hdot_eval] at ha0 hb0
    have hsplit : ∀ x : Fin k → Fin N,
        (∑ l : Fin k, u.1 (l, x l)) =
          u.1 (j, x j) + ∑ l ∈ Finset.univ.filter (fun l : Fin k => j < l), u.1 (l, x l) := by
      intro x
      have hpart : ∑ l : Fin k, u.1 (l, x l) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin k => l < j), u.1 (l, x l)) +
          u.1 (j, x j) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin k => j < l), u.1 (l, x l)) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
          (fun l => l < j) (fun l => u.1 (l, x l))).symm
        rw [h1]
        have h2 := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun l : Fin k => ¬(l < j))
          (fun l => l = j) (fun l => u.1 (l, x l))).symm
        rw [h2, ← add_assoc]
        congr 1
        · congr 1
          have hsing : (Finset.univ.filter fun l : Fin k => ¬(l < j)).filter (fun l => l = j) = {j} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          rw [hsing, Finset.sum_singleton]
        · congr 1
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.1) (Ne.symm h.2),
            fun h => ⟨not_lt.mpr (le_of_lt h), ne_of_gt h⟩⟩
      have hlt0 : ∑ l ∈ Finset.univ.filter (fun l : Fin k => l < j), u.1 (l, x l) = 0 :=
        Finset.sum_eq_zero fun l hl => u.2.2 l (Finset.mem_filter.mp hl).2 (x l)
      rw [hpart, hlt0, zero_add]
    rw [hsplit xa, hxa_j] at ha0
    rw [hsplit xb, hxb_j] at hb0
    have htail_eq :
        (∑ l ∈ Finset.univ.filter (fun l : Fin k => j < l), u.1 (l, xa l)) =
        (∑ l ∈ Finset.univ.filter (fun l : Fin k => j < l), u.1 (l, xb l)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hjl := (Finset.mem_filter.mp hl).2
      rw [hxa_tail l hjl, hxb_tail l hjl]
    rw [htail_eq] at ha0
    have hdiff : u.1 (j, a) - u.1 (j, b) = 0 := by
      have := congr_arg₂ (· - ·) ha0 hb0
      simpa using this
    exact sub_eq_zero.mp hdiff

/-- **6-Line Rank-Density AM-GM Consequence (Real Form, `565d2e87`)**:
For any `k ≥ 1` and `E : Finset (Fin k → Fin N)`,
`|E|^{1/k} ≤ (rank_{𝔽₂}(E) + k) / k`. -/
theorem rank_density_amgm_real {k N : ℕ} (hk : 1 ≤ k) (E : Finset (Fin k → Fin N)) :
    (E.card : ℝ) ^ (1 / (k : ℝ)) ≤ ((rankF2 E + k : ℕ) : ℝ) / (k : ℝ) := by
  obtain ⟨p, hp_le, hp_sum, hcard⟩ := rank_density_product_bound E
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ j : Fin k, ((N - p j + 1 : ℕ) : ℝ) = ((rankF2 E + k : ℕ) : ℝ) := by
    have hnat : ∑ j : Fin k, (N - p j + 1) = rankF2 E + k := by
      have h1 : (∑ j : Fin k, (N - p j + 1)) + ∑ j : Fin k, p j = k * N + k := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin k, (N - p j + 1) + p j = N + 1 := fun j => by
          have := hp_le j; omega
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        ring
      omega
    exact_mod_cast hnat
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k => (1 : ℝ) / (k : ℝ))
    (fun j : Fin k => ((N - p j + 1 : ℕ) : ℝ))
    (fun _ _ => by positivity)
    (by simp [ne_of_gt hkpos])
    (fun _ _ => Nat.cast_nonneg _)
  have hprod_rpow : ∏ j : Fin k, (((N - p j + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) =
      ((∏ j : Fin k, (N - p j + 1) : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    rw [Nat.cast_prod]
    have haux : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ), (∀ j ∈ s, 0 ≤ f j) →
        ∏ j ∈ s, (f j) ^ (1 / (k : ℝ)) = (∏ j ∈ s, f j) ^ (1 / (k : ℝ)) := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)),
          Real.mul_rpow (hf a (Finset.mem_cons_self a s))
            (Finset.prod_nonneg fun j hj => hf j (Finset.mem_cons_of_mem hj))]
    exact haux Finset.univ _ (fun _ _ => Nat.cast_nonneg _)
  rw [hprod_rpow] at hamgm
  have hrhs : ∑ j : Fin k, (1 / (k : ℝ)) * ((N - p j + 1 : ℕ) : ℝ) =
      ((rankF2 E + k : ℕ) : ℝ) / (k : ℝ) := by
    rw [← Finset.mul_sum, hsum_eq, one_div_mul_eq_div]
  rw [hrhs] at hamgm
  have hcard_rpow : (E.card : ℝ) ^ (1 / (k : ℝ)) ≤
      ((∏ j : Fin k, (N - p j + 1) : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) (by positivity)
  exact le_trans hcard_rpow hamgm

/-- **6-Line Rank-Density AM-GM Consequence (Exact Integer Form, `565d2e87`)**:
For any `E : Finset (Fin k → Fin N)`, `k^k * |E| ≤ (rank_{𝔽₂}(E) + k)^k`. -/
theorem rank_density_amgm_nat {k N : ℕ} (E : Finset (Fin k → Fin N)) :
    k ^ k * E.card ≤ (rankF2 E + k) ^ k := by
  cases k with
  | zero =>
    have hle1 : E.card ≤ 1 := by
      calc E.card ≤ Fintype.card (Fin 0 → Fin N) := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_pos m
    have hkpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk
    have hreal := rank_density_amgm_real hk E
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hreal (m + 1)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have hone : 1 / ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) = 1 :=
      one_div_mul_cancel (ne_of_gt hkpos)
    rw [hone, Real.rpow_one, div_pow, le_div_iff₀ (pow_pos hkpos _)] at hpow
    have hcast : ((E.card * (m + 1) ^ (m + 1) : ℕ) : ℝ) ≤
        (((rankF2 E + (m + 1)) ^ (m + 1) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using hpow
    have hnat := Nat.cast_le (α := ℝ).mp hcast
    rwa [Nat.mul_comm] at hnat

end FormulaComposition
