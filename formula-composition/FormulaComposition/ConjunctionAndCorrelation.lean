module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Conjunction Identity, Correlation Tail Cauchy–Schwarz, and L₁ / Parseval Step

Machine-checked Lean 4.36 formalization of:
1. **3-Line Conjunction Identity (`15aa8245` Ingredient 2)**:
   Pointwise identity `1_{p₁ ∧ p₂ ∧ p₃} = (1/8) ∑_{S ⊆ Fin 3} (-1)^|S| ∏_{i ∈ S} (-1)^{pᵢ}`
   (`conjunction_fourier_identity`) and the one-sided error consequence
   `μ(P₁ ∧ P₂ ∧ P₃) ≤ 1/8 + (1/8) ∑_{S ⊂neq [3]} |E[χ_S (-1)^G]| + 2Δ`
   (`one_sided_conjunction_bound`).
2. **Correlation Tail Cauchy–Schwarz Identity (`15aa8245` Ingredient 3)**:
   For any `g : (Fin k → Fin N) → ℝ` and nonempty `A : Finset (Fin k → Fin N → Bool)`,
   `(E_{R ∈ A} E_x [g(x) (-1)^{G_k(R)(x)}])^2 ≤ ‖g‖₂² · E_{R, R' ∈ A} [∏_j (1 - 2 d_H(R_j, R'_j) / N)]`
   (`correlation_tail_cauchy_schwarz`).
3. **Exact L₁ / Parseval Step (`f398baaa` Step 2 & Step 4)**:
   `Pr[Ψ = G] = (1 - μ(G)) - E[Ψ (-1)^G]` (`prob_eq_one_sub_mu_sub_corr`) and
   `|E[Ψ (-1)^G]| ≤ ε_approx + L₁(P) · η_corr` (`l1_approx_correlation_bound`).
-/

namespace FormulaComposition

open scoped BigOperators

/-- Boolean indicator `1_b ∈ {0, 1} ⊂ ℝ`. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Boolean sign `(-1)^b ∈ {-1, 1} ⊂ ℝ`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by
  cases b <;> simp [boolSign]

@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

theorem boolSign_mul_boolSign (a b : Bool) :
    boolSign a * boolSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [boolSign]

/-- Uniform expectation of `f : X → ℝ` over a finite type `X`. -/
noncomputable def expUnif {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, f x) / (Fintype.card X : ℝ)

/-- Uniform expectation over a finite subset `A : Finset α`. -/
noncomputable def expFinset {α : Type*} (A : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ A, f a) / (A.card : ℝ)

/-- Finite Cauchy–Schwarz inequality on a `Finset`:
`(∑ i ∈ s, f i * g i)^2 ≤ (∑ i ∈ s, (f i)^2) * (∑ i ∈ s, (g i)^2)`. -/
theorem finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 : ∀ i j, (f i * g j - f j * g i) ^ 2 =
        (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i) ^ 2 * (g j) ^ 2 =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h3 : ∑ i ∈ s, ∑ j ∈ s, (f j) ^ 2 * (g i) ^ 2 =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [Finset.sum_comm]
      exact h2
    have h4 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((f i * g i) * (f j * g j)) =
        2 * (∑ i ∈ s, f i * g i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h2, h3, h4]
    ring
  linarith

/-- Expectation form of finite Cauchy–Schwarz over a nonempty `Fintype`. -/
theorem expUnif_cauchy_schwarz {X : Type*} [Fintype X] [Nonempty X] (f g : X → ℝ) :
    (expUnif fun x => f x * g x) ^ 2 ≤
      expUnif (fun x => (f x) ^ 2) * expUnif (fun x => (g x) ^ 2) := by
  unfold expUnif
  have hc : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (finset_cauchy_schwarz Finset.univ f g) (sq_nonneg _)

/-! ## 1. 3-Line Conjunction Identity (`15aa8245` Ingredient 2) -/

/-- **3-Line Conjunction Identity**: For any `p : Fin 3 → Bool`,
`1_{p₀ ∧ p₁ ∧ p₂} = (1/8) ∑_{S ⊆ Fin 3} (-1)^|S| ∏_{i ∈ S} (-1)^{pᵢ}`. -/
theorem conjunction_fourier_identity (p : Fin 3 → Bool) :
    boolInd (p 0 && p 1 && p 2) =
      (1 / 8 : ℝ) * ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * ∏ i ∈ S, boolSign (p i) := by
  have hprod : ∏ i : Fin 3, (1 - boolSign (p i)) =
      ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * ∏ i ∈ S, boolSign (p i) := by
    have h := Finset.prod_add (fun i : Fin 3 => -(boolSign (p i))) (fun _ => (1 : ℝ)) Finset.univ
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at h
    have h' : ∏ i : Fin 3, (1 - boolSign (p i)) = ∏ i : Fin 3, (-(boolSign (p i)) + 1) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [h', h]
    have hpow : (Finset.univ : Finset (Fin 3)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
  rw [← hprod, Fin.prod_univ_three]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> norm_num [boolInd, boolSign]

/-- Character `χ_S(x) = ∏_{i ∈ S} (-1)^{P_i(x)}` for a triple of Boolean predicates `P`. -/
def tripleChar {X : Type*} (P : Fin 3 → X → Bool) (S : Finset (Fin 3)) (x : X) : ℝ :=
  ∏ i ∈ S, boolSign (P i x)

/-- Pointwise identity linking `1_{P∧}` to `-1_{P∧} (-1)^G + 2 · 1_{P∧ ∧ ¬G}`. -/
theorem boolInd_eq_neg_mul_sign_add_two_err (p g : Bool) :
    boolInd p = -(boolInd p * boolSign g) + 2 * boolInd (p && !g) := by
  cases p <;> cases g <;> norm_num [boolInd, boolSign]

/-- **One-Sided Error Consequence (`15aa8245` Ingredient 2)**:
If `P : Fin 3 → X → Bool` has false-positive rate `μ(P₁ ∧ P₂ ∧ P₃ ∧ ¬G) ≤ Δ`, then
`μ(P₁ ∧ P₂ ∧ P₃) ≤ 1/8 + (1/8) ∑_{S ⊂neq [3]} |E[χ_S (-1)^G]| + 2Δ`. -/
theorem one_sided_conjunction_bound {X : Type*} [Fintype X] [Nonempty X]
    (P : Fin 3 → X → Bool) (G : X → Bool) (Δ : ℝ)
    (hΔ : expUnif (fun x => boolInd ((P 0 x && P 1 x && P 2 x) && !(G x))) ≤ Δ) :
    expUnif (fun x => boolInd (P 0 x && P 1 x && P 2 x)) ≤
      1 / 8 +
        (1 / 8) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ,
          |expUnif (fun x => tripleChar P S x * boolSign (G x))| +
        2 * Δ := by
  have hc : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: μ(P∧) = -E[1_{P∧} (-1)^G] + 2 μ(P∧ ∧ ¬G)
  have h1 : expUnif (fun x => boolInd (P 0 x && P 1 x && P 2 x)) =
      -(expUnif (fun x => boolInd (P 0 x && P 1 x && P 2 x) * boolSign (G x))) +
        2 * expUnif (fun x => boolInd ((P 0 x && P 1 x && P 2 x) && !(G x))) := by
    unfold expUnif
    have hpt : ∀ x : X, boolInd (P 0 x && P 1 x && P 2 x) =
        -(boolInd (P 0 x && P 1 x && P 2 x) * boolSign (G x)) +
          2 * boolInd ((P 0 x && P 1 x && P 2 x) && !(G x)) := fun x =>
      boolInd_eq_neg_mul_sign_add_two_err _ (G x)
    rw [Finset.sum_congr rfl fun x _ => hpt x]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  -- Step 2: Expand 1_{P∧} via conjunction_fourier_identity
  have h2 : -(expUnif (fun x => boolInd (P 0 x && P 1 x && P 2 x) * boolSign (G x))) =
      -(1 / 8 : ℝ) * ∑ S : Finset (Fin 3),
        (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x)) := by
    unfold expUnif tripleChar
    have hpt : ∀ x : X, boolInd (P 0 x && P 1 x && P 2 x) * boolSign (G x) =
        (1 / 8 : ℝ) * ∑ S : Finset (Fin 3),
          (-1 : ℝ) ^ S.card * ((∏ i ∈ S, boolSign (P i x)) * boolSign (G x)) := by
      intro x
      rw [conjunction_fourier_identity (fun i => P i x)]
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hdiv : ∀ (c : ℝ) (f : Finset (Fin 3) → ℝ),
        (∑ S : Finset (Fin 3), f S) / c = ∑ S : Finset (Fin 3), f S / c := by
      intro c f; rw [Finset.sum_div]
    rw [mul_div_assoc, hdiv]
    have hterm : ∀ S : Finset (Fin 3),
        ((-1 : ℝ) ^ S.card * ∑ x : X, (∏ i ∈ S, boolSign (P i x)) * boolSign (G x)) /
            (Fintype.card X : ℝ) =
          (-1 : ℝ) ^ S.card *
            ((∑ x : X, (∏ i ∈ S, boolSign (P i x)) * boolSign (G x)) / (Fintype.card X : ℝ)) := by
      intro S; rw [mul_div_assoc]
    simp_rw [hterm]
    ring
  -- Step 3: Split off S = univ and bound |E[χ_univ (-1)^G]| ≤ 1
  have h3 : -(1 / 8 : ℝ) * ∑ S : Finset (Fin 3),
        (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x)) ≤
      1 / 8 +
        (1 / 8) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ,
          |expUnif (fun x => tripleChar P S x * boolSign (G x))| := by
    have hle_abs : -(1 / 8 : ℝ) * ∑ S : Finset (Fin 3),
          (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x)) ≤
        (1 / 8 : ℝ) * ∑ S : Finset (Fin 3),
          |expUnif (fun x => tripleChar P S x * boolSign (G x))| := by
      have htri : |∑ S : Finset (Fin 3),
            (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x))| ≤
          ∑ S : Finset (Fin 3),
            |expUnif (fun x => tripleChar P S x * boolSign (G x))| := by
        calc |∑ S : Finset (Fin 3),
                (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x))|
            ≤ ∑ S : Finset (Fin 3),
                |(-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ S : Finset (Fin 3),
                |expUnif (fun x => tripleChar P S x * boolSign (G x))| := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hneg := neg_le_abs (∑ S : Finset (Fin 3),
        (-1 : ℝ) ^ S.card * expUnif (fun x => tripleChar P S x * boolSign (G x)))
      linarith
    have huniv_split :
        ∑ S : Finset (Fin 3), |expUnif (fun x => tripleChar P S x * boolSign (G x))| =
          |expUnif (fun x => tripleChar P Finset.univ x * boolSign (G x))| +
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ,
              |expUnif (fun x => tripleChar P S x * boolSign (G x))| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have huniv_le : |expUnif (fun x => tripleChar P Finset.univ x * boolSign (G x))| ≤ 1 := by
      unfold expUnif tripleChar
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      calc |∑ x : X, (∏ i ∈ Finset.univ, boolSign (P i x)) * boolSign (G x)|
          ≤ ∑ x : X, |(∏ i ∈ Finset.univ, boolSign (P i x)) * boolSign (G x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _x : X, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fin.prod_univ_three, abs_mul, abs_mul, abs_mul]
            simp [abs_boolSign]
        _ = (Fintype.card X : ℝ) := by simp
    linarith
  linarith

/-! ## 2. Correlation Tail Cauchy–Schwarz Identity (`15aa8245` Ingredient 3) -/

/-- Sign of the `k`-way XOR function `(-1)^{G_k(R)(x)} = ∏_{j=1}^k (-1)^{R_j(x_j)}`. -/
def kWayXorSign {k N : ℕ} (R : Fin k → Fin N → Bool) (x : Fin k → Fin N) : ℝ :=
  ∏ j : Fin k, boolSign (R j (x j))

/-- Hamming distance between two Boolean tables on `Fin N`. -/
def hammingDist {N : ℕ} (u v : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun a : Fin N => u a ≠ v a).card

private theorem sum_boolSign_mul_eq_sub_two_hamming {N : ℕ} (u v : Fin N → Bool) :
    (∑ a : Fin N, boolSign (u a) * boolSign (v a)) = (N : ℝ) - 2 * (hammingDist u v : ℝ) := by
  have hpt : ∀ a : Fin N, boolSign (u a) * boolSign (v a) = 1 - 2 * (if u a ≠ v a then (1 : ℝ) else 0) := by
    intro a
    rw [boolSign_mul_boolSign]
    by_cases h : u a = v a
    · simp [h]
    · simp [h]; norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [hammingDist]

/-- **Correlation Tail Cauchy–Schwarz Identity (`15aa8245` Ingredient 3)**:
For any `g : (Fin k → Fin N) → ℝ` and nonempty `A : Finset (Fin k → Fin N → Bool)` with `N > 0`,
`(E_{R ∈ A} E_x [g(x) (-1)^{G_k(R)(x)}])^2 ≤ ‖g‖₂² · E_{R, R' ∈ A} [∏_j (1 - 2 d_H(R_j, R'_j) / N)]`. -/
theorem correlation_tail_cauchy_schwarz {k N : ℕ} [NeZero N]
    (g : (Fin k → Fin N) → ℝ)
    (A : Finset (Fin k → Fin N → Bool)) :
    (expFinset A (fun R => expUnif (fun x => g x * kWayXorSign R x))) ^ 2 ≤
      expUnif (fun x => (g x) ^ 2) *
        expFinset A (fun R => expFinset A (fun R' =>
          ∏ j : Fin k, (1 - 2 * (hammingDist (R j) (R' j) : ℝ) / (N : ℝ)))) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  -- Define h(x) = E_{R ∈ A} [(-1)^{G_k(R)(x)}]
  let h : (Fin k → Fin N) → ℝ := fun x => expFinset A (fun R => kWayXorSign R x)
  -- Step 1: Swap expectations E_{R ∈ A} E_x [g(x) (-1)^{G_k(R)(x)}] = E_x [g(x) h(x)]
  have hswap : expFinset A (fun R => expUnif (fun x => g x * kWayXorSign R x)) =
      expUnif (fun x => g x * h x) := by
    unfold expFinset expUnif h
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold expFinset
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => by ring
  rw [hswap]
  -- Step 2: Apply Cauchy–Schwarz over x
  have hcs := expUnif_cauchy_schwarz g h
  -- Step 3: Evaluate E_x [h(x)^2] = E_{R, R' ∈ A} [∏_j (1 - 2 d_H(R_j, R'_j) / N)]
  have hnorm : expUnif (fun x => (h x) ^ 2) =
      expFinset A (fun R => expFinset A (fun R' =>
        ∏ j : Fin k, (1 - 2 * (hammingDist (R j) (R' j) : ℝ) / (N : ℝ)))) := by
    -- First expand h(x)^2 as double expectation over R, R' ∈ A
    have hsq : ∀ x : Fin k → Fin N, (h x) ^ 2 =
        expFinset A (fun R => expFinset A (fun R' => kWayXorSign R x * kWayXorSign R' x)) := by
      intro x
      unfold h expFinset
      rw [sq, div_mul_div_comm, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun R _ => ?_
      refine Finset.sum_congr rfl fun R' _ => by ring
    simp_rw [hsq]
    -- Swap E_x inside E_{R ∈ A} E_{R' ∈ A}
    have hswap2 :
        expUnif (fun x => expFinset A (fun R => expFinset A (fun R' =>
          kWayXorSign R x * kWayXorSign R' x))) =
        expFinset A (fun R => expFinset A (fun R' =>
          expUnif (fun x => kWayXorSign R x * kWayXorSign R' x))) := by
      unfold expUnif expFinset
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R' _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap2]
    -- Evaluate inner E_x [(-1)^{G_k(R)(x)} (-1)^{G_k(R')(x)}] by factoring over j : Fin k
    congr 1; ext R; congr 1; ext R'
    unfold expUnif kWayXorSign
    have hcard : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
      simp
    rw [hcard]
    have hmul : ∀ x : Fin k → Fin N,
        (∏ j : Fin k, boolSign (R j (x j))) * (∏ j : Fin k, boolSign (R' j (x j))) =
          ∏ j : Fin k, (boolSign (R j (x j)) * boolSign (R' j (x j))) := by
      intro x; rw [← Finset.prod_mul_distrib]
    simp_rw [hmul]
    have hprod_sum : (∑ x : Fin k → Fin N, ∏ j : Fin k, (boolSign (R j (x j)) * boolSign (R' j (x j)))) =
        ∏ j : Fin k, ∑ a : Fin N, (boolSign (R j a) * boolSign (R' j a)) :=
      (Fintype.prod_sum (fun j a => boolSign (R j a) * boolSign (R' j a))).symm
    rw [hprod_sum]
    have hpow : (N : ℝ) ^ k = ∏ _j : Fin k, (N : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sum_boolSign_mul_eq_sub_two_hamming, sub_div, div_self (ne_of_gt hNpos)]
  rw [hnorm] at hcs
  exact hcs

/-! ## 3. Exact L₁ / Parseval Step (`f398baaa` Step 2 & Step 4) -/

/-- Pointwise agreement identity:
`1_{Ψ(x) = G(x)} = (1 - 1_{G(x)}) - 1_{Ψ(x)} · (-1)^{G(x)}`. -/
theorem boolInd_beq_eq_one_sub_sub_mul_sign (ψ g : Bool) :
    boolInd (ψ == g) = (1 - boolInd g) - boolInd ψ * boolSign g := by
  cases ψ <;> cases g <;> norm_num [boolInd, boolSign]

/-- **Exact Agreement-Correlation Identity (`f398baaa` Step 2)**:
`Pr[Ψ = G] = (1 - μ(G)) - E[Ψ · (-1)^G]`. -/
theorem prob_eq_one_sub_mu_sub_corr {X : Type*} [Fintype X] [Nonempty X]
    (Ψ G : X → Bool) :
    expUnif (fun x => boolInd (Ψ x == G x)) =
      (1 - expUnif (fun x => boolInd (G x))) -
        expUnif (fun x => boolInd (Ψ x) * boolSign (G x)) := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  unfold expUnif
  simp_rw [boolInd_beq_eq_one_sub_sub_mul_sign, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **L₁ Triangle-Inequality Approximation Bound (`f398baaa` Step 4)**:
If `P(x) = ∑_{i ∈ I} c_i · φ_i(x)` approximates `Ψ` with `E[|1_Ψ - P|] ≤ ε_approx`
and every basis function satisfies `|E[φ_i · (-1)^G]| ≤ η_corr`, then
`|E[1_Ψ · (-1)^G]| ≤ ε_approx + (∑_{i ∈ I} |c_i|) · η_corr`. -/
theorem l1_approx_correlation_bound {X ι : Type*} [Fintype X] [Nonempty X]
    (Ψ G : X → Bool) (I : Finset ι) (c : ι → ℝ) (φ : ι → X → ℝ)
    (ε_approx η_corr : ℝ)
    (happrox : expUnif (fun x => |boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x|) ≤ ε_approx)
    (hcorr : ∀ i ∈ I, |expUnif (fun x => φ i x * boolSign (G x))| ≤ η_corr) :
    |expUnif (fun x => boolInd (Ψ x) * boolSign (G x))| ≤
      ε_approx + (∑ i ∈ I, |c i|) * η_corr := by
  have hc : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Split Ψ = (Ψ - P) + P
  have hsplit : expUnif (fun x => boolInd (Ψ x) * boolSign (G x)) =
      expUnif (fun x => (boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x)) +
        ∑ i ∈ I, c i * expUnif (fun x => φ i x * boolSign (G x)) := by
    unfold expUnif
    have hpt : ∀ x : X, boolInd (Ψ x) * boolSign (G x) =
        (boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x) +
          ∑ i ∈ I, c i * (φ i x * boolSign (G x)) := by
      intro x
      rw [sub_mul, Finset.sum_mul]
      have : ∑ i ∈ I, c i * φ i x * boolSign (G x) = ∑ i ∈ I, c i * (φ i x * boolSign (G x)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    simp_rw [hpt, Finset.sum_add_distrib, add_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsplit]
  have hterm1 : |expUnif (fun x => (boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x))| ≤
      ε_approx := by
    unfold expUnif at happrox ⊢
    calc |(∑ x : X, (boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x)) / (Fintype.card X : ℝ)|
        = |∑ x : X, (boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x)| / (Fintype.card X : ℝ) := by
          rw [abs_div, abs_of_pos hc]
      _ ≤ (∑ x : X, |(boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x) * boolSign (G x)|) / (Fintype.card X : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hc)
      _ = (∑ x : X, |boolInd (Ψ x) - ∑ i ∈ I, c i * φ i x|) / (Fintype.card X : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_boolSign, mul_one]
      _ ≤ ε_approx := happrox
  have hterm2 : |∑ i ∈ I, c i * expUnif (fun x => φ i x * boolSign (G x))| ≤
      (∑ i ∈ I, |c i|) * η_corr := by
    calc |∑ i ∈ I, c i * expUnif (fun x => φ i x * boolSign (G x))|
        ≤ ∑ i ∈ I, |c i * expUnif (fun x => φ i x * boolSign (G x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ I, |c i| * |expUnif (fun x => φ i x * boolSign (G x))| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i ∈ I, |c i| * η_corr :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcorr i hi) (abs_nonneg _)
      _ = (∑ i ∈ I, |c i|) * η_corr := by rw [← Finset.sum_mul]
  exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

end FormulaComposition
