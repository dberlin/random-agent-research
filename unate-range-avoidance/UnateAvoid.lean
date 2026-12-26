module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Unate Range Avoidance and Exact PTF Degree of Monotone/Unate Functions

This file formally verifies the core algebraic and algorithmic theorems for
all-`k` unate `NC^0_k` range avoidance:

1. **Theorem 1 (Upper Bound & Weak-PTF Construction)**: For every `k ≥ 2` and every
   monotone `f : (Fin k → Bool) → Bool`, the explicit integer polynomial `P_d` plus
   linear tie-breaker yields:
   - a strict PTF of degree `≤ ⌊k/2⌋` with exact margin `≥ 1` on all of `{0,1}^k`
     (for both odd `k = 2d+1` and even `k = 2d`), and
   - for even `k = 2t` (`t ≥ 2`), a degree-`(t-1)` integer weak-PTF whose tie set
     is contained in the middle layer `S_t = {y : |y| = t}`.
   Unate functions follow immediately by the degree-preserving variable-flip map.
2. **Antipodal-Pair Cancellation Identity & Full `𝔽₂`-Degree-`(t-1)` Representation
   (Theorem 2 Core)**: Over any commutative ring `R` (specializing to both `ℝ` and
   `ZMod 2`), for any `A : Finset (Fin (2*t))` of cardinality `t ≥ 1`,
   `∏ i ∈ A, X i - (-1)^t • ∏ i ∈ A, (1 - X i)`
   expands as `- ∑ S ⊂neq A, (-1)^(t - |S|) • ∏ i ∈ S, X i`, hence has total degree
   `≤ t - 1`, and evaluates on the middle layer `S_t` to `1[z = y_A] - (-1)^t 1[z = ȳ_A]`.
   Consequently, for all `t ≥ 2`, every `g : (Fin (2*t) → Bool) → ZMod 2` satisfying
   `g(z̄) = g(z) + t (mod 2)` on `S_t` is represented on `S_t` by an `𝔽₂`-polynomial
   of degree `≤ t - 1`.
3. **Theorem 3 Soundness**: Both the odd-`k` strict-PTF kernel Avoid algorithm and
   the even-`k` weak-PTF + `𝔽₂`-tie RREF kernel Avoid algorithm are 100% sound.
4. **Theorems 4 & 5 Soundness & Symmetric Minority Zero-Sets**:
   - `zero_ptf_unified_avoid_sound` proves soundness of the Unified Zero-Set +
     Strict-PTF Kernel Avoid algorithm for arbitrary `(B₁, B₂)` partitions, covering
     both Theorem 4 (general `NC^0_4`-Avoid at `M = D(r, 2) + 1`) and Theorem 5
     (all-mixed symmetric `NC^0_k`-Avoid at `M = D(r, ⌈k/2⌉) + 1`).
   - `symmetric_minority_zero_set` proves that every symmetric `k`-ary Boolean function
     `g : Fin (k + 1) → Bool` has a minority-weight product polynomial
     `∏_{w ∈ W_b} (∑ y_i - w)` of degree `≤ (k + 1) / 2` vanishing iff `g(|y|) = b`.
-/

open scoped BigOperators
open Finset MvPolynomial

namespace UnateAvoid

/-! ## Helper degree lemmas for `MvPolynomial` -/

lemma totalDegree_X_le_one {R : Type*} [CommSemiring R] {ι : Type*} (i : ι) :
    (X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · rw [totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at h
    have h0 : (X i : MvPolynomial ι R) = 0 := Subsingleton.elim _ _
    rw [h0, totalDegree_zero]
    exact Nat.zero_le 1

lemma totalDegree_prod_le {R : Type*} [CommSemiring R] {ι α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma totalDegree_sum_le {R : Type*} [CommSemiring R] {ι α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R) (d : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-! ## Section 1: Monotone & Unate Functions and Explicit PTFs (Theorem 1 Upper Bound) -/

/-- Hamming weight of a Boolean vector `y : Fin k → Bool`. -/
def weight {k : ℕ} (y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i => y i = true).card

/-- Pointwise order on `{0,1}^k`: `x ≤ y` iff `x i = true → y i = true` for all `i`. -/
def cubeLe {k : ℕ} (x y : Fin k → Bool) : Prop :=
  ∀ i : Fin k, x i = true → y i = true

/-- A Boolean function is monotone if `x ≤ y → f x = true → f y = true`. -/
def IsMonotone {k : ℕ} (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ x y : Fin k → Bool, cubeLe x y → f x = true → f y = true

/-- Flip coordinates specified by a sign pattern `s : Fin k → Bool`. -/
def flipInput {k : ℕ} (s y : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (s i) (y i)

/-- A Boolean function is unate with sign pattern `s` if `y ↦ f (flipInput s y)` is monotone. -/
def IsUnate {k : ℕ} (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ s : Fin k → Bool, IsMonotone (fun y => f (flipInput s y))

/-- Embed `{0,1}^k` into `R^k` via `false ↦ 0, true ↦ 1`. -/
def boolToRing {R : Type*} [Zero R] [One R] {k : ℕ} (y : Fin k → Bool) : Fin k → R :=
  fun i => if y i then 1 else 0

/-- Monomial `∏_{x_i = 1} X_i` in `MvPolynomial (Fin k) ℤ`. -/
noncomputable def posMonomial {k : ℕ} (x : Fin k → Bool) : MvPolynomial (Fin k) ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i => x i = true), X i

/-- Monomial `∏_{x_i = 0} (1 - X_i)` in `MvPolynomial (Fin k) ℤ`. -/
noncomputable def negMonomial {k : ℕ} (x : Fin k → Bool) : MvPolynomial (Fin k) ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i => x i = false), (1 - X i)

/-- The core integer polynomial `P_d(y)` for a Boolean function `f`. -/
noncomputable def polyP {k : ℕ} (d : ℕ) (f : (Fin k → Bool) → Bool) :
    MvPolynomial (Fin k) ℤ :=
  (∑ x ∈ Finset.univ.filter (fun x => f x = true ∧ weight x ≤ d), posMonomial x) -
  (∑ x ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x), negMonomial x)

/-- Odd-`k` (`k = 2d + 1`) strict PTF polynomial `Q_odd(y) = (k+1) P_d(y) + (2 ∑ y_i - k)`. -/
noncomputable def polyQOdd (d : ℕ) (f : (Fin (2 * d + 1) → Bool) → Bool) :
    MvPolynomial (Fin (2 * d + 1)) ℤ :=
  ((2 * d + 2 : ℤ) • polyP d f) +
  ((2 : ℤ) • (∑ i : Fin (2 * d + 1), X i) - C (2 * d + 1 : ℤ))

/-- Even-`k` (`k = 2d`) strict PTF polynomial `Q_even(y) = (d+1) P_d(y) + (∑ y_i - d)`. -/
noncomputable def polyQEven (d : ℕ) (f : (Fin (2 * d) → Bool) → Bool) :
    MvPolynomial (Fin (2 * d)) ℤ :=
  ((d + 1 : ℤ) • polyP d f) +
  ((∑ i : Fin (2 * d), X i) - C (d : ℤ))

/-- Even-`k` (`k = 2t`) degree-`(t-1)` weak-PTF polynomial `Q_weak(y) = (t+1) P_{t-1}(y) + (∑ y_i - t)`. -/
noncomputable def polyQWeak (t : ℕ) (f : (Fin (2 * t) → Bool) → Bool) :
    MvPolynomial (Fin (2 * t)) ℤ :=
  ((t + 1 : ℤ) • polyP (t - 1) f) +
  ((∑ i : Fin (2 * t), X i) - C (t : ℤ))

/-! ### Evaluation lemmas for `posMonomial`, `negMonomial`, and `polyP` -/

lemma eval_posMonomial {k : ℕ} (x y : Fin k → Bool) :
    eval (boolToRing (R := ℤ) y) (posMonomial x) =
      if ∀ i, x i = true → y i = true then 1 else 0 := by
  classical
  unfold posMonomial
  rw [map_prod]
  simp only [eval_X, boolToRing]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [h i hi]
  · push Not at h
    rcases h with ⟨i, hxi, hyi⟩
    have hyf : y i = false := by cases h' : y i <;> simp_all
    apply Finset.prod_eq_zero (i := i)
    · simp [hxi]
    · simp [hyf]

lemma eval_negMonomial {k : ℕ} (x y : Fin k → Bool) :
    eval (boolToRing (R := ℤ) y) (negMonomial x) =
      if ∀ i, x i = false → y i = false then 1 else 0 := by
  classical
  unfold negMonomial
  rw [map_prod]
  simp only [map_sub, map_one, eval_X, boolToRing]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [h i hi]
  · push Not at h
    rcases h with ⟨i, hxi, hyi⟩
    have hyt : y i = true := by cases h' : y i <;> simp_all
    apply Finset.prod_eq_zero (i := i)
    · simp [hxi]
    · simp [hyt]

lemma eval_sum_X {k : ℕ} (y : Fin k → Bool) :
    eval (boolToRing (R := ℤ) y) (∑ i : Fin k, X i) = (weight y : ℤ) := by
  rw [map_sum]
  simp only [eval_X, boolToRing, weight]
  rw [← Finset.sum_filter (p := fun i => y i = true)]
  simp

lemma weight_le_k {k : ℕ} (y : Fin k → Bool) : weight y ≤ k := by
  unfold weight
  calc (Finset.univ.filter fun i => y i = true).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Fintype.card_fin k

lemma card_false_eq {k : ℕ} (x : Fin k → Bool) :
    (Finset.univ.filter fun i => x i = false).card = k - weight x := by
  unfold weight
  have hdisj : Disjoint (Finset.univ.filter fun i => x i = true)
      (Finset.univ.filter fun i => x i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : (Finset.univ.filter fun i => x i = true) ∪
      (Finset.univ.filter fun i => x i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  have hcard : (Finset.univ.filter fun i => x i = true).card +
      (Finset.univ.filter fun i => x i = false).card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

lemma eval_polyP_true_nonneg {k : ℕ} (d : ℕ) {f : (Fin k → Bool) → Bool}
    (hf : IsMonotone f) {y : Fin k → Bool} (hy : f y = true) :
    0 ≤ eval (boolToRing (R := ℤ) y) (polyP d f) := by
  classical
  unfold polyP
  rw [map_sub, map_sum, map_sum]
  have hneg : ∑ x ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x),
      eval (boolToRing (R := ℤ) y) (negMonomial x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [eval_negMonomial]
    have hnot : ¬ ∀ i, x i = false → y i = false := by
      intro hle
      have hcube : cubeLe y x := by
        intro i hyi
        by_contra hxi
        have hxf : x i = false := by cases h' : x i <;> simp_all
        have hyf := hle i hxf
        rw [hyi] at hyf
        exact Bool.noConfusion hyf
      have hfx := hf y x hcube hy
      rw [hx.1] at hfx
      exact Bool.noConfusion hfx
    simp [hnot]
  rw [hneg, sub_zero]
  apply Finset.sum_nonneg
  intro x _
  rw [eval_posMonomial]
  split_ifs <;> norm_num

lemma eval_polyP_true_ge_one {k : ℕ} (d : ℕ) {f : (Fin k → Bool) → Bool}
    (hf : IsMonotone f) {y : Fin k → Bool} (hy : f y = true) (hw : weight y ≤ d) :
    1 ≤ eval (boolToRing (R := ℤ) y) (polyP d f) := by
  classical
  unfold polyP
  rw [map_sub, map_sum, map_sum]
  have hneg : ∑ x ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x),
      eval (boolToRing (R := ℤ) y) (negMonomial x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [eval_negMonomial]
    have hnot : ¬ ∀ i, x i = false → y i = false := by
      intro hle
      have hcube : cubeLe y x := by
        intro i hyi
        by_contra hxi
        have hxf : x i = false := by cases h' : x i <;> simp_all
        have hyf := hle i hxf
        rw [hyi] at hyf
        exact Bool.noConfusion hyf
      have hfx := hf y x hcube hy
      rw [hx.1] at hfx
      exact Bool.noConfusion hfx
    simp [hnot]
  rw [hneg, sub_zero]
  have hmem : y ∈ Finset.univ.filter (fun x => f x = true ∧ weight x ≤ d) := by
    simp [hy, hw]
  have hterm : eval (boolToRing (R := ℤ) y) (posMonomial y) = 1 := by
    rw [eval_posMonomial]
    simp
  calc (1 : ℤ) = eval (boolToRing (R := ℤ) y) (posMonomial y) := hterm.symm
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = true ∧ weight x ≤ d),
          eval (boolToRing (R := ℤ) y) (posMonomial x) := by
      apply Finset.single_le_sum (f := fun x => eval (boolToRing (R := ℤ) y) (posMonomial x))
      · intro x _
        rw [eval_posMonomial]
        split_ifs <;> norm_num
      · exact hmem

lemma eval_polyP_false_nonpos {k : ℕ} (d : ℕ) {f : (Fin k → Bool) → Bool}
    (hf : IsMonotone f) {y : Fin k → Bool} (hy : f y = false) :
    eval (boolToRing (R := ℤ) y) (polyP d f) ≤ 0 := by
  classical
  unfold polyP
  rw [map_sub, map_sum, map_sum]
  have hpos : ∑ x ∈ Finset.univ.filter (fun x => f x = true ∧ weight x ≤ d),
      eval (boolToRing (R := ℤ) y) (posMonomial x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [eval_posMonomial]
    have hnot : ¬ ∀ i, x i = true → y i = true := by
      intro hle
      have hfy := hf x y hle hx.1
      rw [hy] at hfy
      exact Bool.noConfusion hfy
    simp [hnot]
  rw [hpos, zero_sub]
  have hnonneg : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x),
      eval (boolToRing (R := ℤ) y) (negMonomial x) := by
    apply Finset.sum_nonneg
    intro x _
    rw [eval_negMonomial]
    split_ifs <;> norm_num
  omega

lemma eval_polyP_false_le_neg_one {k : ℕ} (d : ℕ) {f : (Fin k → Bool) → Bool}
    (hf : IsMonotone f) {y : Fin k → Bool} (hy : f y = false) (hw : k - d ≤ weight y) :
    eval (boolToRing (R := ℤ) y) (polyP d f) ≤ -1 := by
  classical
  unfold polyP
  rw [map_sub, map_sum, map_sum]
  have hpos : ∑ x ∈ Finset.univ.filter (fun x => f x = true ∧ weight x ≤ d),
      eval (boolToRing (R := ℤ) y) (posMonomial x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [eval_posMonomial]
    have hnot : ¬ ∀ i, x i = true → y i = true := by
      intro hle
      have hfy := hf x y hle hx.1
      rw [hy] at hfy
      exact Bool.noConfusion hfy
    simp [hnot]
  rw [hpos, zero_sub]
  have hmem : y ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ y, hy, hw⟩
  have hterm : eval (boolToRing (R := ℤ) y) (negMonomial y) = 1 := by
    rw [eval_negMonomial]
    simp
  have hge : (1 : ℤ) ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = false ∧ k - d ≤ weight x),
      eval (boolToRing (R := ℤ) y) (negMonomial x) := by
    calc (1 : ℤ) = eval (boolToRing (R := ℤ) y) (negMonomial y) := hterm.symm
      _ ≤ _ := by
        apply Finset.single_le_sum (f := fun x => eval (boolToRing (R := ℤ) y) (negMonomial x))
        · intro x _
          rw [eval_negMonomial]
          split_ifs <;> norm_num
        · exact hmem
  omega

/-! ### Degree bounds for `polyP`, `polyQOdd`, `polyQEven`, `polyQWeak` -/

lemma totalDegree_posMonomial_le {k : ℕ} (x : Fin k → Bool) :
    (posMonomial x).totalDegree ≤ weight x := by
  unfold posMonomial weight
  calc (∏ i ∈ Finset.univ.filter (fun i => x i = true), (X i : MvPolynomial (Fin k) ℤ)).totalDegree
      ≤ ∑ i ∈ Finset.univ.filter (fun i => x i = true), (X i : MvPolynomial (Fin k) ℤ).totalDegree :=
        totalDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => x i = true), 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact totalDegree_X_le_one i
    _ = (Finset.univ.filter (fun i => x i = true)).card := by simp

lemma totalDegree_negMonomial_le {k : ℕ} (x : Fin k → Bool) :
    (negMonomial x).totalDegree ≤ k - weight x := by
  unfold negMonomial
  rw [← card_false_eq x]
  calc (∏ i ∈ Finset.univ.filter (fun i => x i = false),
          ((1 : MvPolynomial (Fin k) ℤ) - X i)).totalDegree
      ≤ ∑ i ∈ Finset.univ.filter (fun i => x i = false),
          ((1 : MvPolynomial (Fin k) ℤ) - X i).totalDegree :=
        totalDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => x i = false), 1 := by
        apply Finset.sum_le_sum
        intro i _
        calc ((1 : MvPolynomial (Fin k) ℤ) - X i).totalDegree
            ≤ max (1 : MvPolynomial (Fin k) ℤ).totalDegree (X i : MvPolynomial (Fin k) ℤ).totalDegree :=
              totalDegree_sub _ _
          _ ≤ max 0 1 := max_le_max (by simp) (totalDegree_X_le_one i)
          _ = 1 := by norm_num
    _ = (Finset.univ.filter (fun i => x i = false)).card := by simp

lemma totalDegree_polyP_le {k : ℕ} (d : ℕ) (f : (Fin k → Bool) → Bool) :
    (polyP d f).totalDegree ≤ d := by
  unfold polyP
  refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
  · apply totalDegree_sum_le
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact le_trans (totalDegree_posMonomial_le x) hx.2
  · apply totalDegree_sum_le
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hle := totalDegree_negMonomial_le x
    omega

lemma totalDegree_sum_X_le {k : ℕ} :
    (∑ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)).totalDegree ≤ 1 := by
  apply totalDegree_sum_le
  intro i _
  exact totalDegree_X_le_one i

/-- **Theorem 1 (Upper Bound, Odd `k = 2d + 1`)**: `polyQOdd d f` has degree `≤ max d 1`
(hence `≤ d = ⌊k/2⌋` for all `d ≥ 1`) and exact strict margin `≥ 1` on all of `{0,1}^k`. -/
theorem theorem1_upper_odd (d : ℕ) (f : (Fin (2 * d + 1) → Bool) → Bool) (hf : IsMonotone f) :
    (polyQOdd d f).totalDegree ≤ max d 1 ∧
    (∀ y, f y = true → 1 ≤ eval (boolToRing (R := ℤ) y) (polyQOdd d f)) ∧
    (∀ y, f y = false → eval (boolToRing (R := ℤ) y) (polyQOdd d f) ≤ -1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold polyQOdd
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_smul_le _ _) (le_trans (totalDegree_polyP_le d f) (le_max_left d 1))
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (totalDegree_smul_le _ _) (le_trans totalDegree_sum_X_le (le_max_right d 1))
      · rw [totalDegree_C]; exact Nat.zero_le _
  · intro y hy
    unfold polyQOdd
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * d + 1 := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : weight y ≤ d
    · have hP := eval_polyP_true_ge_one d hf hy hwd
      nlinarith
    · have hP := eval_polyP_true_nonneg d hf hy
      have hwgt : (d : ℤ) + 1 ≤ weight y := by omega
      nlinarith
  · intro y hy
    unfold polyQOdd
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * d + 1 := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : 2 * d + 1 - d ≤ weight y
    · have hP := eval_polyP_false_le_neg_one d hf hy hwd
      nlinarith
    · have hP := eval_polyP_false_nonpos d hf hy
      have hwlt : (weight y : ℤ) ≤ d := by omega
      nlinarith

/-- **Theorem 1 (Upper Bound, Even `k = 2d`)**: `polyQEven d f` has degree `≤ max d 1`
(hence `≤ d = ⌊k/2⌋` for all `d ≥ 1`) and exact strict margin `≥ 1` on all of `{0,1}^k`. -/
theorem theorem1_upper_even (d : ℕ) (f : (Fin (2 * d) → Bool) → Bool) (hf : IsMonotone f) :
    (polyQEven d f).totalDegree ≤ max d 1 ∧
    (∀ y, f y = true → 1 ≤ eval (boolToRing (R := ℤ) y) (polyQEven d f)) ∧
    (∀ y, f y = false → eval (boolToRing (R := ℤ) y) (polyQEven d f) ≤ -1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold polyQEven
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_smul_le _ _) (le_trans (totalDegree_polyP_le d f) (le_max_left d 1))
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans totalDegree_sum_X_le (le_max_right d 1)
      · rw [totalDegree_C]; exact Nat.zero_le _
  · intro y hy
    unfold polyQEven
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * d := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : weight y ≤ d
    · have hP := eval_polyP_true_ge_one d hf hy hwd
      nlinarith
    · have hP := eval_polyP_true_nonneg d hf hy
      have hwgt : (d : ℤ) + 1 ≤ weight y := by omega
      nlinarith
  · intro y hy
    unfold polyQEven
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * d := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : 2 * d - d ≤ weight y
    · have hP := eval_polyP_false_le_neg_one d hf hy hwd
      nlinarith
    · have hP := eval_polyP_false_nonpos d hf hy
      have hwlt : (weight y : ℤ) ≤ d - 1 := by omega
      nlinarith

/-- **Theorem 2 (Weak-PTF Construction, Even `k = 2t`, `t ≥ 2`)**: `polyQWeak t f` has
degree `≤ t - 1`, is a weak-PTF (`f y = true → Q ≥ 0`, `f y = false → Q ≤ 0`), and its
tie set `{y : Q(y) = 0}` is contained in the middle layer `S_t = {y : weight y = t}`. -/
theorem theorem2_weak_ptf (t : ℕ) (ht : 2 ≤ t) (f : (Fin (2 * t) → Bool) → Bool)
    (hf : IsMonotone f) :
    (polyQWeak t f).totalDegree ≤ t - 1 ∧
    (∀ y, f y = true → 0 ≤ eval (boolToRing (R := ℤ) y) (polyQWeak t f)) ∧
    (∀ y, f y = false → eval (boolToRing (R := ℤ) y) (polyQWeak t f) ≤ 0) ∧
    (∀ y, eval (boolToRing (R := ℤ) y) (polyQWeak t f) = 0 → weight y = t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyQWeak
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_smul_le _ _) (totalDegree_polyP_le (t - 1) f)
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans totalDegree_sum_X_le (by omega)
      · rw [totalDegree_C]; exact Nat.zero_le _
  · intro y hy
    unfold polyQWeak
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * t := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : weight y ≤ t - 1
    · have hP := eval_polyP_true_ge_one (t - 1) hf hy hwd
      nlinarith
    · have hP := eval_polyP_true_nonneg (t - 1) hf hy
      have hwgt : (t : ℤ) ≤ weight y := by omega
      nlinarith
  · intro y hy
    unfold polyQWeak
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul]
    have hwk : (weight y : ℤ) ≤ 2 * t := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    by_cases hwd : 2 * t - (t - 1) ≤ weight y
    · have hP := eval_polyP_false_le_neg_one (t - 1) hf hy hwd
      nlinarith
    · have hP := eval_polyP_false_nonpos (t - 1) hf hy
      have hwlt : (weight y : ℤ) ≤ t := by omega
      nlinarith
  · intro y hzero
    unfold polyQWeak at hzero
    simp only [map_add, map_sub, map_zsmul, eval_C, eval_sum_X, smul_eq_mul] at hzero
    have hwk : (weight y : ℤ) ≤ 2 * t := by exact_mod_cast weight_le_k y
    have hw0 : (0 : ℤ) ≤ weight y := Nat.cast_nonneg _
    cases hfy : f y
    · by_cases hwd : 2 * t - (t - 1) ≤ weight y
      · have hP := eval_polyP_false_le_neg_one (t - 1) hf hfy hwd
        nlinarith
      · have hP := eval_polyP_false_nonpos (t - 1) hf hfy
        by_contra hne
        have hwlt : (weight y : ℤ) ≤ t - 1 := by omega
        nlinarith
    · by_cases hwd : weight y ≤ t - 1
      · have hP := eval_polyP_true_ge_one (t - 1) hf hfy hwd
        nlinarith
      · have hP := eval_polyP_true_nonneg (t - 1) hf hfy
        by_contra hne
        have hwgt : (t : ℤ) + 1 ≤ weight y := by omega
        nlinarith

/-- Affine sign-flip algebra homomorphism on `MvPolynomial (Fin k) ℤ`:
replaces `X i` with `1 - X i` if `s i = true`, and keeps `X i` if `s i = false`. -/
noncomputable def flipPoly {k : ℕ} (s : Fin k → Bool) :
    MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval fun i => if s i then (1 - X i) else X i

lemma eval_flipPoly {k : ℕ} (s y : Fin k → Bool) (p : MvPolynomial (Fin k) ℤ) :
    eval (boolToRing (R := ℤ) y) (flipPoly s p) =
      eval (boolToRing (R := ℤ) (flipInput s y)) p := by
  unfold flipPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases hsi : s i <;> cases hyi : y i <;> simp [boolToRing, flipInput, hsi, hyi]

lemma totalDegree_flipPoly_le {k : ℕ} (s : Fin k → Bool) (p : MvPolynomial (Fin k) ℤ) :
    (flipPoly s p).totalDegree ≤ p.totalDegree := by
  unfold flipPoly
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply totalDegree_sum_le
  intro m hm
  refine le_trans (totalDegree_mul _ _) ?_
  have hc : (algebraMap ℤ (MvPolynomial (Fin k) ℤ) (p.coeff m)).totalDegree = 0 := by
    change (C (p.coeff m) : MvPolynomial (Fin k) ℤ).totalDegree = 0
    exact totalDegree_C _
  rw [hc, zero_add]
  refine le_trans (totalDegree_prod_le _ _) ?_
  calc ∑ i : Fin k, ((if s i then (1 : MvPolynomial (Fin k) ℤ) - X i else X i) ^ m i).totalDegree
      ≤ ∑ i : Fin k, m i * (if s i then (1 : MvPolynomial (Fin k) ℤ) - X i else X i).totalDegree := by
        apply Finset.sum_le_sum
        intro i _
        exact totalDegree_pow _ _
    _ ≤ ∑ i : Fin k, m i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.mul_le_mul_left
        cases s i
        · simp
        · simp only [↓reduceIte]
          calc ((1 : MvPolynomial (Fin k) ℤ) - X i).totalDegree
              ≤ max (1 : MvPolynomial (Fin k) ℤ).totalDegree (X i : MvPolynomial (Fin k) ℤ).totalDegree :=
                totalDegree_sub _ _
            _ ≤ max 0 1 := max_le_max (by simp) (totalDegree_X_le_one i)
            _ = 1 := by norm_num
    _ = m.sum (fun _ e => e) := by
        simp [Finsupp.sum_fintype]
    _ ≤ p.totalDegree := Finset.le_sup (f := fun m : Fin k →₀ ℕ => m.sum fun _ e => e) hm

/-- **Theorem 1 (Unified Upper Bound for All Unate Functions, `k ≥ 2`)**:
Every unate `f : (Fin k → Bool) → Bool` has a strict integer PTF of degree `≤ k / 2`
with exact margin `≥ 1` on all of `{0,1}^k`. -/
theorem theorem1_upper_unate {k : ℕ} (hk : 2 ≤ k) (f : (Fin k → Bool) → Bool)
    (hf : IsUnate f) :
    ∃ Q : MvPolynomial (Fin k) ℤ,
      Q.totalDegree ≤ k / 2 ∧
      (∀ y, f y = true → 1 ≤ eval (boolToRing (R := ℤ) y) Q) ∧
      (∀ y, f y = false → eval (boolToRing (R := ℤ) y) Q ≤ -1) := by
  rcases hf with ⟨s, hs⟩
  have hmono : ∃ Qm : MvPolynomial (Fin k) ℤ,
      Qm.totalDegree ≤ k / 2 ∧
      (∀ y, f (flipInput s y) = true → 1 ≤ eval (boolToRing (R := ℤ) y) Qm) ∧
      (∀ y, f (flipInput s y) = false → eval (boolToRing (R := ℤ) y) Qm ≤ -1) := by
    rcases Nat.even_or_odd k with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · have hd : 1 ≤ d := by omega
      let e : Fin (2 * d) ≃ Fin (d + d) := finCongr (by omega)
      let g : (Fin (2 * d) → Bool) → Bool := fun y => f (flipInput s (y ∘ e.symm))
      have hg : IsMonotone g := by
        intro x y hxy hgx
        apply hs (x ∘ e.symm) (y ∘ e.symm)
        · intro i hi
          exact hxy (e.symm i) hi
        · exact hgx
      have hres := theorem1_upper_even d g hg
      let Qm : MvPolynomial (Fin (d + d)) ℤ := rename e (polyQEven d g)
      refine ⟨Qm, ?_, ?_, ?_⟩
      · have hdeg : Qm.totalDegree ≤ (polyQEven d g).totalDegree := totalDegree_rename_le e _
        have hmax : max d 1 = d := max_eq_left hd
        have hdiv : (d + d) / 2 = d := by omega
        omega
      · intro y hy
        have heval : eval (boolToRing (R := ℤ) y) Qm =
            eval (boolToRing (R := ℤ) (y ∘ e)) (polyQEven d g) := by
          dsimp only [Qm]
          rw [eval_rename]
          rfl
        rw [heval]
        apply hres.2.1 (y ∘ e)
        have hcomp : (y ∘ e) ∘ e.symm = y := by funext i; simp
        simp [g, hcomp, hy]
      · intro y hy
        have heval : eval (boolToRing (R := ℤ) y) Qm =
            eval (boolToRing (R := ℤ) (y ∘ e)) (polyQEven d g) := by
          dsimp only [Qm]
          rw [eval_rename]
          rfl
        rw [heval]
        apply hres.2.2 (y ∘ e)
        have hcomp : (y ∘ e) ∘ e.symm = y := by funext i; simp
        simp [g, hcomp, hy]
    · have hd : 1 ≤ d := by omega
      have hres := theorem1_upper_odd d (fun y => f (flipInput s y)) hs
      refine ⟨polyQOdd d (fun y => f (flipInput s y)), ?_, hres.2.1, hres.2.2⟩
      have hmax : max d 1 = d := max_eq_left hd
      have hdiv : (2 * d + 1) / 2 = d := by omega
      omega
  rcases hmono with ⟨Qm, hdeg, hpos, hneg⟩
  refine ⟨flipPoly s Qm, le_trans (totalDegree_flipPoly_le s Qm) hdeg, ?_, ?_⟩
  · intro y hy
    rw [eval_flipPoly]
    apply hpos (flipInput s y)
    have hinv : flipInput s (flipInput s y) = y := by
      funext i; unfold flipInput; cases s i <;> cases y i <;> rfl
    rw [hinv]
    exact hy
  · intro y hy
    rw [eval_flipPoly]
    apply hneg (flipInput s y)
    have hinv : flipInput s (flipInput s y) = y := by
      funext i; unfold flipInput; cases s i <;> cases y i <;> rfl
    rw [hinv]
    exact hy

/-! ## Section 2: Antipodal-Pair Cancellation Identity (Theorem 2 Core) -/

/-- Over any commutative ring `R`, for any finite set `A : Finset ι`,
`∏ i ∈ A, (1 - X i) = ∑ S ∈ A.powerset, (-1)^S.card • ∏ i ∈ S, X i`. -/
lemma prod_one_sub_X_eq_sum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (A : Finset ι) :
    ∏ i ∈ A, ((1 : MvPolynomial ι R) - X i) =
      ∑ S ∈ A.powerset, ((-1 : R) ^ S.card : R) • (∏ i ∈ S, (X i : MvPolynomial ι R)) := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro S₁ hS₁ S₂ hS₂ heq
        have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
      rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro S hS
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem haS, Finset.prod_insert haS, pow_succ]
      simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hmem
      rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

/-- **Antipodal-Pair Cancellation Identity (Polynomial Form, Any `CommRing R`)**:
For any `A : Finset ι`,
`∏ i ∈ A, X i - (-1)^|A| • ∏ i ∈ A, (1 - X i) = - ∑ S ∈ A.powerset.erase A, (-1)^(|A| - |S|) • ∏ i ∈ S, X i`. -/
theorem antipodal_cancellation_poly {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (A : Finset ι) :
    (∏ i ∈ A, (X i : MvPolynomial ι R)) -
      ((-1 : R) ^ A.card) • (∏ i ∈ A, ((1 : MvPolynomial ι R) - X i)) =
    - ∑ S ∈ A.powerset.erase A,
        ((-1 : R) ^ (A.card - S.card)) • (∏ i ∈ S, (X i : MvPolynomial ι R)) := by
  rw [prod_one_sub_X_eq_sum, Finset.smul_sum]
  have hmem : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl A)
  rw [← Finset.add_sum_erase _ _ hmem]
  have hdiag : ((-1 : R) ^ A.card) • (((-1 : R) ^ A.card) • (∏ i ∈ A, (X i : MvPolynomial ι R))) =
      ∏ i ∈ A, (X i : MvPolynomial ι R) := by
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [hdiag, sub_add_eq_sub_sub, sub_self, zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hsub : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  have hcard : S.card ≤ A.card := Finset.card_le_card hsub
  rw [smul_smul, ← pow_add]
  congr 1
  have hpow : (-1 : R) ^ (A.card + S.card) = (-1 : R) ^ (A.card - S.card) := by
    have hsplit : A.card + S.card = (A.card - S.card) + 2 * S.card := by omega
    rw [hsplit, pow_add, pow_mul]
    simp
  exact hpow

/-- **Antipodal-Pair Cancellation Degree Bound (Any `CommRing R`)**:
When `A` is nonempty, `∏ i ∈ A, X i - (-1)^|A| • ∏ i ∈ A, (1 - X i)` has total degree `≤ |A| - 1`. -/
theorem antipodal_cancellation_totalDegree {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (hA : 1 ≤ A.card) :
    ((∏ i ∈ A, (X i : MvPolynomial ι R)) -
      ((-1 : R) ^ A.card) • (∏ i ∈ A, ((1 : MvPolynomial ι R) - X i))).totalDegree ≤
      A.card - 1 := by
  rw [antipodal_cancellation_poly, totalDegree_neg]
  apply totalDegree_sum_le
  intro S hS
  have hne : S ≠ A := (Finset.mem_erase.mp hS).1
  have hsub : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  have hlt : S.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  refine le_trans (totalDegree_smul_le _ _) ?_
  calc (∏ i ∈ S, (X i : MvPolynomial ι R)).totalDegree
      ≤ ∑ i ∈ S, (X i : MvPolynomial ι R).totalDegree := totalDegree_prod_le _ _
    _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum (fun i _ => totalDegree_X_le_one i)
    _ = S.card := by simp
    _ ≤ A.card - 1 := by omega

/-- On the middle layer `S_t = {z : weight z = t}` of `{0,1}^{2t}`, `∏_{i ∈ A} z_i` is the
exact indicator `1[z = y_A]` and `∏_{i ∈ A} (1 - z_i)` is the exact indicator `1[z = ȳ_A]`. -/
theorem antipodal_middle_layer_eval {R : Type*} [CommRing R] {t : ℕ}
    (A : Finset (Fin (2 * t))) (hA : A.card = t)
    (z : Fin (2 * t) → Bool) (hz : weight z = t) :
    eval (boolToRing (R := R) z)
      ((∏ i ∈ A, (X i : MvPolynomial (Fin (2 * t)) R)) -
        ((-1 : R) ^ t) • (∏ i ∈ A, ((1 : MvPolynomial (Fin (2 * t)) R) - X i))) =
    (if (Finset.univ.filter fun i => z i = true) = A then (1 : R) else 0) -
    ((-1 : R) ^ t) * (if (Finset.univ.filter fun i => z i = true) = Aᶜ then (1 : R) else 0) := by
  classical
  let Z : Finset (Fin (2 * t)) := Finset.univ.filter fun i => z i = true
  have hZcard : Z.card = t := hz
  have hprod1 : eval (boolToRing (R := R) z) (∏ i ∈ A, (X i : MvPolynomial (Fin (2 * t)) R)) =
      if Z = A then (1 : R) else 0 := by
    rw [map_prod]
    simp only [eval_X, boolToRing]
    by_cases hZA : Z = A
    · simp only [hZA, ↓reduceIte]
      apply Finset.prod_eq_one
      intro i hi
      have : i ∈ Z := hZA.symm ▸ hi
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this]
    · simp only [hZA, ↓reduceIte]
      have hnot : ¬ (A ⊆ Z) := by
        intro hsub
        exact hZA (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [Finset.not_subset] at hnot
      rcases hnot with ⟨i, hiA, hiZ⟩
      have hzf : z i = false := by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hiZ
        cases h' : z i <;> simp_all
      exact Finset.prod_eq_zero hiA (by simp [hzf])
  have hprod2 : eval (boolToRing (R := R) z)
      (∏ i ∈ A, ((1 : MvPolynomial (Fin (2 * t)) R) - X i)) =
      if Z = Aᶜ then (1 : R) else 0 := by
    rw [map_prod]
    simp only [map_sub, map_one, eval_X, boolToRing]
    have hAc_card : Aᶜ.card = t := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    by_cases hZAc : Z = Aᶜ
    · simp only [hZAc, ↓reduceIte]
      apply Finset.prod_eq_one
      intro i hi
      have : i ∉ Z := by
        rw [hZAc, Finset.mem_compl]
        exact not_not.mpr hi
      have hzf : z i = false := by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h' : z i <;> simp_all
      simp [hzf]
    · simp only [hZAc, ↓reduceIte]
      have hnot : ¬ (Z ⊆ Aᶜ) := by
        intro hsub
        exact hZAc (Finset.eq_of_subset_of_card_le hsub (by omega))
      rw [Finset.not_subset] at hnot
      rcases hnot with ⟨i, hiZ, hiAc⟩
      have hiA : i ∈ A := by
        rw [Finset.mem_compl] at hiAc
        exact not_not.mp hiAc
      have hzt : z i = true := by
        simpa [Z] using hiZ
      exact Finset.prod_eq_zero hiA (by simp [hzt])
  rw [map_sub, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C, hprod1, hprod2]

/-! ### Full `𝔽₂`-Degree-`(t-1)` Representation Theorem on the Middle Layer `S_t` -/

/-- Bitwise complement `z̄` of a Boolean vector `z`. -/
def bitNeg {k : ℕ} (z : Fin k → Bool) : Fin k → Bool :=
  fun i => !(z i)

/-- Indicator Boolean vector `y_A` of a subset `A ⊆ Fin k`. -/
def indicatorVec {k : ℕ} (A : Finset (Fin k)) : Fin k → Bool :=
  fun i => decide (i ∈ A)

/-- Antipodal-pair polynomial over `ZMod 2` for a `t`-subset `A ⊆ Fin (2*t)`. -/
noncomputable def pairPolyF2 {t : ℕ} (A : Finset (Fin (2 * t))) :
    MvPolynomial (Fin (2 * t)) (ZMod 2) :=
  (∏ i ∈ A, (X i : MvPolynomial (Fin (2 * t)) (ZMod 2))) -
    ((-1 : ZMod 2) ^ t) • (∏ i ∈ A, ((1 : MvPolynomial (Fin (2 * t)) (ZMod 2)) - X i))

lemma neg_one_zmod2 : (-1 : ZMod 2) = 1 := by decide

lemma indicatorVec_filter {k : ℕ} (z : Fin k → Bool) :
    indicatorVec (Finset.univ.filter fun i => z i = true) = z := by
  funext i
  simp only [indicatorVec, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : z i <;> simp

lemma indicatorVec_filter_compl {k : ℕ} (z : Fin k → Bool) :
    indicatorVec (Finset.univ.filter fun i => z i = true)ᶜ = bitNeg z := by
  funext i
  simp only [indicatorVec, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, bitNeg]
  cases h : z i <;> simp

/-- **Theorem 2 (`𝔽₂`-Tie Representation on `S_t`, All `t ≥ 2`)**:
Every function `g : (Fin (2*t) → Bool) → ZMod 2` satisfying the antipodal parity law
`g (bitNeg z) = g z + (t : ZMod 2)` on the middle layer `S_t = {z : weight z = t}` is
exactly represented on `S_t` by a polynomial `R : MvPolynomial (Fin (2*t)) (ZMod 2)` of
total degree `≤ t - 1`. -/
theorem f2_middle_layer_rep (t : ℕ) (ht : 2 ≤ t)
    (g : (Fin (2 * t) → Bool) → ZMod 2)
    (hantip : ∀ z : Fin (2 * t) → Bool, weight z = t → g (bitNeg z) = g z + (t : ZMod 2)) :
    ∃ R : MvPolynomial (Fin (2 * t)) (ZMod 2),
      R.totalDegree ≤ t - 1 ∧
      ∀ z : Fin (2 * t) → Bool, weight z = t →
        eval (boolToRing (R := ZMod 2) z) R = g z := by
  classical
  let i₀ : Fin (2 * t) := ⟨0, by omega⟩
  let h : (Fin (2 * t) → Bool) → ZMod 2 :=
    fun z => g z + (t : ZMod 2) * (if z i₀ then 1 else 0)
  have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
  have hsym : ∀ z : Fin (2 * t) → Bool, weight z = t → h (bitNeg z) = h z := by
    intro z hz
    simp only [h, hantip z hz, bitNeg]
    rcases Bool.eq_false_or_eq_true (z i₀) with hz0 | hz0
    · simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one]
    · simp only [hz0, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      rw [add_assoc, h2z, add_zero]
  let F₀ : Finset (Finset (Fin (2 * t))) :=
    Finset.univ.filter (fun A => A.card = t ∧ i₀ ∈ A)
  let R : MvPolynomial (Fin (2 * t)) (ZMod 2) :=
    (∑ A ∈ F₀, (h (indicatorVec A)) • pairPolyF2 A) +
      ((t : ZMod 2) • (X i₀ : MvPolynomial (Fin (2 * t)) (ZMod 2)))
  refine ⟨R, ?_, ?_⟩
  · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · apply totalDegree_sum_le
      intro A hA
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine le_trans (totalDegree_smul_le _ _) ?_
      have hdeg := antipodal_cancellation_totalDegree (R := ZMod 2) A (by omega)
      rw [hA.1] at hdeg
      exact hdeg
    · refine le_trans (totalDegree_smul_le _ _) ?_
      exact le_trans (totalDegree_X_le_one i₀) (by omega)
  · intro z hz
    let Z : Finset (Fin (2 * t)) := Finset.univ.filter fun i => z i = true
    have hZcard : Z.card = t := hz
    have hZc_card : Zᶜ.card = t := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have heval_pair : ∀ A ∈ F₀,
        eval (boolToRing (R := ZMod 2) z) (pairPolyF2 A) =
          (if Z = A then (1 : ZMod 2) else 0) + (if Z = Aᶜ then (1 : ZMod 2) else 0) := by
      intro A hA
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      unfold pairPolyF2
      rw [antipodal_middle_layer_eval (R := ZMod 2) A hA.1 z hz]
      rw [neg_one_zmod2, one_pow, one_mul, sub_eq_add_neg]
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      rw [hneg]
    have hsum : eval (boolToRing (R := ZMod 2) z)
        (∑ A ∈ F₀, (h (indicatorVec A)) • pairPolyF2 A) = h z := by
      rw [map_sum]
      have hsmul : ∀ A ∈ F₀,
          eval (boolToRing (R := ZMod 2) z) ((h (indicatorVec A)) • pairPolyF2 A) =
            h (indicatorVec A) * eval (boolToRing (R := ZMod 2) z) (pairPolyF2 A) := by
        intro A _
        rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C]
      rw [Finset.sum_congr rfl hsmul]
      by_cases hz0 : z i₀ = true
      · have hZmem : Z ∈ F₀ := by
          simp [F₀, hZcard, Z, hz0]
        rw [Finset.sum_eq_single Z]
        · rw [heval_pair Z hZmem]
          have hZne : Z ≠ Zᶜ := by
            intro heq
            have hi : i₀ ∈ Z := by simp [Z, hz0]
            have hni : i₀ ∉ Zᶜ := by simp [hi]
            exact hni (heq ▸ hi)
          simp only [↓reduceIte, hZne, add_zero, mul_one]
          rw [indicatorVec_filter]
        · intro A hA hne
          rw [heval_pair A hA]
          have h1 : Z ≠ A := hne.symm
          have h2 : Z ≠ Aᶜ := by
            intro heq
            simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            have hi : i₀ ∈ Z := by simp [Z, hz0]
            have hni : i₀ ∉ Aᶜ := by simp [hA.2]
            exact hni (heq ▸ hi)
          simp [h1, h2]
        · intro hnot; exact absurd hZmem hnot
      · have hz0f : z i₀ = false := by cases h' : z i₀ <;> simp_all
        have hZcmem : Zᶜ ∈ F₀ := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hZc_card, by simp [Z, hz0f]⟩
        rw [Finset.sum_eq_single Zᶜ]
        · rw [heval_pair Zᶜ hZcmem]
          have h1 : Z ≠ Zᶜ := by
            intro heq
            have hi : i₀ ∈ Zᶜ := by simp [Z, hz0f]
            have hni : i₀ ∉ Z := by simp [Z, hz0f]
            exact hni (heq.symm ▸ hi)
          simp only [h1, ↓reduceIte, compl_compl, zero_add, mul_one]
          rw [indicatorVec_filter_compl, hsym z hz]
        · intro A hA hne
          rw [heval_pair A hA]
          have h1 : Z ≠ A := by
            intro heq
            simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            have hni : i₀ ∉ Z := by simp [Z, hz0f]
            exact hni (heq ▸ hA.2)
          have h2 : Z ≠ Aᶜ := by
            intro heq
            apply hne
            rw [heq, compl_compl]
          simp [h1, h2]
        · intro hnot; exact absurd hZcmem hnot
    simp only [R, map_add, hsum, h]
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C, eval_X]
    simp only [boolToRing]
    rw [add_assoc, h2z, add_zero]

/-! ## Section 3: Theorem 3 Soundness (Odd-`k` and Even-`k` Kernel Avoid) -/

/-- **Theorem 3 (Soundness of Odd-`k` Strict-PTF Kernel Avoid)**:
If every output bit `F x j` is strictly sign-represented by `Q j x`, and `c` is a nonzero
vector in the kernel `∑ j, c j * Q j x = 0`, then `z j = (c j > 0)` is guaranteed to lie
outside the range of `F`. -/
theorem odd_k_kernel_avoid_sound {X : Type*} {M : ℕ}
    (F : X → Fin M → Bool)
    (Q : Fin M → X → ℝ)
    (hpos : ∀ x j, F x j = true → 0 < Q j x)
    (hneg : ∀ x j, F x j = false → Q j x < 0)
    (c : Fin M → ℝ)
    (hne : ∃ j₀ : Fin M, c j₀ ≠ 0)
    (hker : ∀ x : X, ∑ j : Fin M, c j * Q j x = 0) :
    ∀ x : X, F x ≠ fun j => @decide (0 < c j) (Classical.propDecidable _) := by
  classical
  intro x heq
  have hterm_nonneg : ∀ j : Fin M, 0 ≤ c j * Q j x := by
    intro j
    have hFj : F x j = @decide (0 < c j) (Classical.propDecidable _) := congrFun heq j
    by_cases hc : 0 < c j
    · have hFt : F x j = true := by rw [hFj]; exact decide_eq_true hc
      exact le_of_lt (mul_pos hc (hpos x j hFt))
    · by_cases hc0 : c j = 0
      · simp [hc0]
      · have hclt : c j < 0 := lt_of_le_of_ne (not_lt.mp hc) hc0
        have hFf : F x j = false := by rw [hFj]; exact decide_eq_false hc
        exact le_of_lt (mul_pos_of_neg_of_neg hclt (hneg x j hFf))
  rcases hne with ⟨j₀, hj₀⟩
  have hterm_pos : 0 < c j₀ * Q j₀ x := by
    have hFj : F x j₀ = @decide (0 < c j₀) (Classical.propDecidable _) := congrFun heq j₀
    by_cases hc : 0 < c j₀
    · have hFt : F x j₀ = true := by rw [hFj]; exact decide_eq_true hc
      exact mul_pos hc (hpos x j₀ hFt)
    · have hclt : c j₀ < 0 := lt_of_le_of_ne (not_lt.mp hc) hj₀
      have hFf : F x j₀ = false := by rw [hFj]; exact decide_eq_false hc
      exact mul_pos_of_neg_of_neg hclt (hneg x j₀ hFf)
  have hsum_pos : 0 < ∑ j : Fin M, c j * Q j x :=
    Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  linarith [hker x]

/-- **Theorem 3 (Soundness of Even-`k` Weak-PTF + `𝔽₂`-Tie Kernel Avoid)**:
If every output bit `F x j` admits a weak-PTF `Q j` and an `𝔽₂`-tie function `R j` agreeing
with `F x j (mod 2)` whenever `Q j x = 0`, and we have a nonempty `S ⊆ Fin M` with
distinguished `i₀ ∈ S` and a kernel vector `c ∈ ker(A_Q)` such that:
- `c i₀ > 0`,
- `c i < 0` for all `i ∈ S \ {i₀}`, and
- `∑ i ∈ S, R i x = 0` in `ZMod 2` for all `x`,
then `z j = (c j > 0)` is guaranteed to lie outside the range of `F`. -/
theorem even_k_weak_ptf_tie_avoid_sound {X : Type*} {M : ℕ}
    (F : X → Fin M → Bool)
    (Q : Fin M → X → ℝ)
    (R : Fin M → X → ZMod 2)
    (hpos : ∀ x j, F x j = true → 0 ≤ Q j x)
    (hneg : ∀ x j, F x j = false → Q j x ≤ 0)
    (htie : ∀ x j, Q j x = 0 → R j x = if F x j then 1 else 0)
    (S : Finset (Fin M))
    (i₀ : Fin M) (hi₀ : i₀ ∈ S)
    (c : Fin M → ℝ)
    (hker : ∀ x : X, ∑ j : Fin M, c j * Q j x = 0)
    (hc_pos : 0 < c i₀)
    (hc_neg : ∀ i ∈ S, i ≠ i₀ → c i < 0)
    (hRdep : ∀ x : X, ∑ i ∈ S, R i x = 0) :
    ∀ x : X, F x ≠ fun j => @decide (0 < c j) (Classical.propDecidable _) := by
  classical
  intro x heq
  have hterm_nonneg : ∀ j : Fin M, 0 ≤ c j * Q j x := by
    intro j
    have hFj : F x j = @decide (0 < c j) (Classical.propDecidable _) := congrFun heq j
    by_cases hc : 0 < c j
    · have hFt : F x j = true := by rw [hFj]; exact decide_eq_true hc
      exact mul_nonneg (le_of_lt hc) (hpos x j hFt)
    · by_cases hc0 : c j = 0
      · simp [hc0]
      · have hclt : c j < 0 := lt_of_le_of_ne (not_lt.mp hc) hc0
        have hFf : F x j = false := by rw [hFj]; exact decide_eq_false hc
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hclt) (hneg x j hFf)
  have hterm_zero : ∀ j : Fin M, c j * Q j x = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nonneg k)).mp (hker x) j
      (Finset.mem_univ j)
  have hR_eval : ∀ i ∈ S, R i x = if i = i₀ then 1 else 0 := by
    intro i hi
    have hci_ne : c i ≠ 0 := by
      by_cases h : i = i₀
      · subst h; exact ne_of_gt hc_pos
      · exact ne_of_lt (hc_neg i hi h)
    have hQi : Q i x = 0 := (mul_eq_zero.mp (hterm_zero i)).resolve_left hci_ne
    rw [htie x i hQi]
    have hFi : F x i = @decide (0 < c i) (Classical.propDecidable _) := congrFun heq i
    rw [hFi]
    by_cases h : i = i₀
    · subst h
      simp [decide_eq_true hc_pos]
    · have hnot : ¬ (0 < c i) := not_lt.mpr (le_of_lt (hc_neg i hi h))
      simp [h, decide_eq_false hnot]
  have hsum_one : ∑ i ∈ S, R i x = (1 : ZMod 2) := by
    rw [Finset.sum_congr rfl hR_eval]
    simp [hi₀]
  have hcontra : (1 : ZMod 2) = 0 := hsum_one.symm.trans (hRdep x)
  exact one_ne_zero hcontra

/-- **Corollary (RREF Basis Combination for Even-`k` Avoid)**:
Given an RREF kernel basis `b : Fin q → (Fin M → ℝ)` with free-column indices `p : Fin q ↪ Fin M`
satisfying `b a (p b') = if a = b' then 1 else 0`, any nonempty `𝔽₂`-dependence `T ⊆ Fin q`
with `i₀ ∈ T` yields the kernel vector `c = b i₀ - ∑ i ∈ T.erase i₀, b i` satisfying all
hypotheses of `even_k_weak_ptf_tie_avoid_sound`. -/
theorem even_k_rref_avoid_sound {X : Type*} {M q : ℕ}
    (F : X → Fin M → Bool)
    (Q : Fin M → X → ℝ)
    (R : Fin M → X → ZMod 2)
    (hpos : ∀ x j, F x j = true → 0 ≤ Q j x)
    (hneg : ∀ x j, F x j = false → Q j x ≤ 0)
    (htie : ∀ x j, Q j x = 0 → R j x = if F x j then 1 else 0)
    (p : Fin q ↪ Fin M)
    (b : Fin q → Fin M → ℝ)
    (hb_ker : ∀ a : Fin q, ∀ x : X, ∑ j : Fin M, b a j * Q j x = 0)
    (hb_rref : ∀ a a' : Fin q, b a (p a') = if a = a' then 1 else 0)
    (T : Finset (Fin q))
    (i₀ : Fin q) (hi₀ : i₀ ∈ T)
    (hRdep : ∀ x : X, ∑ a ∈ T, R (p a) x = 0) :
    let c : Fin M → ℝ := fun j => b i₀ j - ∑ a ∈ T.erase i₀, b a j
    ∀ x : X, F x ≠ fun j => @decide (0 < c j) (Classical.propDecidable _) := by
  classical
  intro c
  apply even_k_weak_ptf_tie_avoid_sound F Q R hpos hneg htie (T.map p) (p i₀)
    (Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩) c
  · intro x
    simp only [c, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hb_ker i₀ x, Finset.sum_comm]
    have hinner : ∑ a ∈ T.erase i₀, ∑ j : Fin M, b a j * Q j x = 0 :=
      Finset.sum_eq_zero (fun a _ => hb_ker a x)
    rw [hinner, sub_zero]
  · simp only [c, hb_rref]
    have hsum0 : ∑ a ∈ T.erase i₀, (if a = i₀ then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [Finset.ne_of_mem_erase ha]
    simp [hsum0]
  · intro j hj hne
    rcases Finset.mem_map.mp hj with ⟨a, haT, rfl⟩
    have ha_ne : a ≠ i₀ := fun h => hne (congrArg p h)
    have ha_mem : a ∈ T.erase i₀ := Finset.mem_erase.mpr ⟨ha_ne, haT⟩
    simp only [c, hb_rref, ha_ne.symm, ↓reduceIte]
    have hsum1 : ∑ a' ∈ T.erase i₀, (if a' = a then (1 : ℝ) else 0) = 1 := by
      simp [ha_mem]
    linarith
  · intro x
    rw [Finset.sum_map]
    exact hRdep x

/-! ## Section 4: Unified Zero-Set + Strict-PTF Kernel Avoid & Symmetric Minority Zero-Sets (Theorems 4 & 5) -/

/-- **Theorems 4 & 5 (Soundness of Unified Zero-Set + Strict-PTF Kernel Avoid)**:
Given an arbitrary map `F : X → Fin M → Bool` whose coordinates are partitioned by
`isZero : Fin M → Bool` into:
- `B₁ = {j : isZero j = true}`, where `R j` is an exact zero-set function for `F · j = b j`
  (`R j x = 0 ↔ F x j = b j`), and
- `B₂ = {j : isZero j = false}`, where `R j` is a strict PTF for `F · j`
  (`F x j = true → R j x > 0` and `F x j = false → R j x < 0`),
any nonzero kernel vector `c` satisfying `∑ j, c j * R j x = 0` for all `x` yields an
explicit target string `z : Fin M → Bool` outside the range of `F`:
- Case 1 (`supp(c) ∩ B₂ ≠ ∅`): set `z j = b j` on `B₁` and `z j = (c j > 0)` on `B₂`;
  then `∑ j, c j * R j x = ∑_{j ∈ B₂} c j * R j x > 0`, contradiction.
- Case 2 (`supp(c) ∩ B₂ = ∅`): pick `j₀ ∈ supp(c)` (necessarily in `B₁`), set `z j = b j`
  for `j ≠ j₀` and `z j₀ = !(b j₀)`; then `c j₀ * R j₀ x = 0`, forcing `F x j₀ = b j₀ ≠ z j₀`.
This simultaneously proves soundness of Theorem 4 (general `NC^0_4`, 215 zero-set + 7 strict-PTF
NPN classes) and Theorem 5 (all-mixed symmetric `NC^0_k`, where `B₂ = ∅`). -/
theorem zero_ptf_unified_avoid_sound {X : Type*} {M : ℕ}
    (F : X → Fin M → Bool)
    (R : Fin M → X → ℝ)
    (isZero : Fin M → Bool)
    (b : Fin M → Bool)
    (hzero : ∀ x j, isZero j = true → (R j x = 0 ↔ F x j = b j))
    (hpos : ∀ x j, isZero j = false → F x j = true → 0 < R j x)
    (hneg : ∀ x j, isZero j = false → F x j = false → R j x < 0)
    (c : Fin M → ℝ)
    (hne : ∃ j₀ : Fin M, c j₀ ≠ 0)
    (hker : ∀ x : X, ∑ j : Fin M, c j * R j x = 0) :
    ∃ z : Fin M → Bool, ∀ x : X, F x ≠ z := by
  classical
  by_cases hB2 : ∃ j₂ : Fin M, isZero j₂ = false ∧ c j₂ ≠ 0
  · -- Case 1: supp(c) ∩ B₂ ≠ ∅
    let z : Fin M → Bool := fun j =>
      if isZero j then b j else @decide (0 < c j) (Classical.propDecidable _)
    refine ⟨z, fun x heq => ?_⟩
    have hterm_nonneg : ∀ j : Fin M, 0 ≤ c j * R j x := by
      intro j
      have hFj : F x j = z j := congrFun heq j
      cases hiz : isZero j
      · -- j ∈ B₂
        have hFj' : F x j = @decide (0 < c j) (Classical.propDecidable _) := by
          simpa [z, hiz] using hFj
        by_cases hc : 0 < c j
        · have hFt : F x j = true := by rw [hFj']; exact decide_eq_true hc
          exact le_of_lt (mul_pos hc (hpos x j hiz hFt))
        · by_cases hc0 : c j = 0
          · simp [hc0]
          · have hclt : c j < 0 := lt_of_le_of_ne (not_lt.mp hc) hc0
            have hFf : F x j = false := by rw [hFj']; exact decide_eq_false hc
            exact le_of_lt (mul_pos_of_neg_of_neg hclt (hneg x j hiz hFf))
      · -- j ∈ B₁
        have hFb : F x j = b j := by simpa [z, hiz] using hFj
        have hRz : R j x = 0 := (hzero x j hiz).mpr hFb
        simp [hRz]
    rcases hB2 with ⟨j₂, hj₂_B2, hj₂_ne⟩
    have hterm_pos : 0 < c j₂ * R j₂ x := by
      have hFj : F x j₂ = @decide (0 < c j₂) (Classical.propDecidable _) := by
        simpa [z, hj₂_B2] using congrFun heq j₂
      by_cases hc : 0 < c j₂
      · have hFt : F x j₂ = true := by rw [hFj]; exact decide_eq_true hc
        exact mul_pos hc (hpos x j₂ hj₂_B2 hFt)
      · have hclt : c j₂ < 0 := lt_of_le_of_ne (not_lt.mp hc) hj₂_ne
        have hFf : F x j₂ = false := by rw [hFj]; exact decide_eq_false hc
        exact mul_pos_of_neg_of_neg hclt (hneg x j₂ hj₂_B2 hFf)
    have hsum_pos : 0 < ∑ j : Fin M, c j * R j x :=
      Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₂, Finset.mem_univ j₂, hterm_pos⟩
    linarith [hker x]
  · -- Case 2: supp(c) ∩ B₂ = ∅
    push Not at hB2
    rcases hne with ⟨j₀, hj₀_ne⟩
    have hj₀_B1 : isZero j₀ = true := by
      cases hiz : isZero j₀
      · exact absurd (hB2 j₀ hiz) hj₀_ne
      · rfl
    let z : Fin M → Bool := fun j => if j = j₀ then !(b j₀) else b j
    refine ⟨z, fun x heq => ?_⟩
    have hsum_eq : ∑ j : Fin M, c j * R j x = c j₀ * R j₀ x := by
      apply Finset.sum_eq_single j₀
      · intro j _ hne_j
        by_cases hc0 : c j = 0
        · simp [hc0]
        · have hj_B1 : isZero j = true := by
            cases hiz : isZero j
            · exact absurd (hB2 j hiz) hc0
            · rfl
          have hFb : F x j = b j := by simpa [z, hne_j] using congrFun heq j
          have hRz : R j x = 0 := (hzero x j hj_B1).mpr hFb
          simp [hRz]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    have hmul0 : c j₀ * R j₀ x = 0 := hsum_eq.symm.trans (hker x)
    have hR0 : R j₀ x = 0 := (mul_eq_zero.mp hmul0).resolve_left hj₀_ne
    have hFb0 : F x j₀ = b j₀ := (hzero x j₀ hj₀_B1).mp hR0
    have hFz0 : F x j₀ = !(b j₀) := by simpa [z] using congrFun heq j₀
    rw [hFb0] at hFz0
    cases h : b j₀ <;> simp [h] at hFz0

/-- The minority-weight product polynomial `∏_{w ∈ W} (∑_i X_i - w)` in `MvPolynomial (Fin k) ℤ`. -/
noncomputable def symMinorityPoly {k : ℕ} (W : Finset (Fin (k + 1))) :
    MvPolynomial (Fin k) ℤ :=
  ∏ w ∈ W, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)) - C (w.val : ℤ))

/-- **Theorem 5 Core (Symmetric Minority-Weight Exact Zero-Set Polynomial)**:
For any symmetric `k`-ary Boolean function specified by its weight table `g : Fin (k + 1) → Bool`,
there exist a minority output bit `b : Bool` and weight set `W_b = {w : g w = b}` such that:
1. `|W_b| ≤ (k + 1) / 2` (i.e. `⌈k / 2⌉`),
2. `symMinorityPoly W_b = ∏_{w ∈ W_b} (∑_i X_i - w)` has total degree `≤ (k + 1) / 2`, and
3. for every `y : Fin k → Bool`, `symMinorityPoly W_b` vanishes at `y` iff `g(|y|) = b`. -/
theorem symmetric_minority_zero_set {k : ℕ} (g : Fin (k + 1) → Bool) :
    ∃ (b : Bool) (W : Finset (Fin (k + 1))),
      W.card ≤ (k + 1) / 2 ∧
      (symMinorityPoly W).totalDegree ≤ (k + 1) / 2 ∧
      ∀ y : Fin k → Bool,
        eval (boolToRing (R := ℤ) y) (symMinorityPoly W) = 0 ↔
          g ⟨weight y, Nat.lt_succ_of_le (weight_le_k y)⟩ = b := by
  classical
  let Wtrue : Finset (Fin (k + 1)) := Finset.univ.filter fun w => g w = true
  let Wfalse : Finset (Fin (k + 1)) := Finset.univ.filter fun w => g w = false
  have hdisj : Disjoint Wtrue Wfalse := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Wtrue ∪ Wfalse = Finset.univ := by
    ext w
    simp only [Wtrue, Wfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases g w <;> simp
  have hcard_sum : Wtrue.card + Wfalse.card = k + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let b : Bool := decide (Wtrue.card ≤ Wfalse.card)
  let W : Finset (Fin (k + 1)) := Finset.univ.filter fun w => g w = b
  have hWcard : W.card ≤ (k + 1) / 2 := by
    by_cases hle : Wtrue.card ≤ Wfalse.card
    · have hb : b = true := decide_eq_true hle
      have hW : W = Wtrue := by simp [W, Wtrue, hb]
      rw [hW]
      omega
    · have hb : b = false := decide_eq_false hle
      have hW : W = Wfalse := by simp [W, Wfalse, hb]
      rw [hW]
      omega
  have hdeg : (symMinorityPoly W).totalDegree ≤ W.card := by
    unfold symMinorityPoly
    calc (∏ w ∈ W, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)) - C (w.val : ℤ))).totalDegree
        ≤ ∑ w ∈ W, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)) - C (w.val : ℤ)).totalDegree :=
          totalDegree_prod_le _ _
      _ ≤ ∑ _w ∈ W, 1 := by
          apply Finset.sum_le_sum
          intro w _
          refine le_trans (totalDegree_sub _ _) (max_le totalDegree_sum_X_le ?_)
          rw [totalDegree_C]
          exact Nat.zero_le 1
      _ = W.card := by simp
  refine ⟨b, W, hWcard, le_trans hdeg hWcard, ?_⟩
  intro y
  unfold symMinorityPoly
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp only [map_sub, eval_sum_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨w, hwW, hweq⟩
    have hval : weight y = w.val := by exact_mod_cast hweq
    have hw_eq : (⟨weight y, Nat.lt_succ_of_le (weight_le_k y)⟩ : Fin (k + 1)) = w :=
      Fin.ext hval
    rw [hw_eq]
    exact (Finset.mem_filter.mp hwW).2
  · intro hgb
    refine ⟨⟨weight y, Nat.lt_succ_of_le (weight_le_k y)⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩

/-! ## Section 5: Axiom Audit -/

#print axioms theorem1_upper_odd
#print axioms theorem1_upper_even
#print axioms theorem1_upper_unate
#print axioms theorem2_weak_ptf
#print axioms antipodal_cancellation_poly
#print axioms antipodal_cancellation_totalDegree
#print axioms antipodal_middle_layer_eval
#print axioms f2_middle_layer_rep
#print axioms odd_k_kernel_avoid_sound
#print axioms even_k_weak_ptf_tie_avoid_sound
#print axioms even_k_rref_avoid_sound
#print axioms zero_ptf_unified_avoid_sound
#print axioms symmetric_minority_zero_set

end UnateAvoid
