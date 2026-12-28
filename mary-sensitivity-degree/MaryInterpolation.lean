module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace MarySensitivity

section OneVariable

variable {X : Type} [Fintype X] (t : X → ℝ)

/-- Dual weight for extracting one coefficient from values at the nodes `t`. -/
def dual (k : ℕ) (x : X) : ℝ := (Lagrange.basis univ t x).coeff k

lemma dual_pow (ht : Function.Injective t) (k : ℕ) (l : Fin (Fintype.card X)) :
    ∑ x, dual t k x * t x ^ l.val = if k = l.val then 1 else 0 := by
  have hd : (Polynomial.X ^ l.val : ℝ[X]).degree < (univ : Finset X).card := by
    rw [degree_X_pow, card_univ]
    exact_mod_cast l.isLt
  have h := congrArg (fun p : ℝ[X] => p.coeff k)
    (Lagrange.eq_interpolate ht.injOn hd)
  simp only [mul_comm (dual t k _)]
  simpa only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X, dual] using h.symm

lemma sum_dual (ht : Function.Injective t) (k : Fin (Fintype.card X)) :
    ∑ x, dual t k.val x = if k.val = 0 then 1 else 0 := by
  simpa using dual_pow t ht k.val ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩

lemma dual_top_ne_zero (ht : Function.Injective t) (x : X) :
    dual t (Fintype.card X - 1) x ≠ 0 := by
  unfold dual
  have hd := Lagrange.natDegree_basis (s := univ) ht.injOn (mem_univ x)
  rw [card_univ] at hd
  rw [← hd]
  exact leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero ht.injOn (mem_univ x))

lemma dual_eval (ht : Function.Injective t) (x y : X) :
    ∑ k : Fin (Fintype.card X), dual t k.val y * t x ^ k.val = if y = x then 1 else 0 := by
  have hd : (Lagrange.basis univ t y).natDegree < Fintype.card X := by
    rw [Lagrange.natDegree_basis ht.injOn (mem_univ y), card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨x⟩) Nat.one_pos
  change (∑ k : Fin (Fintype.card X), (Lagrange.basis univ t y).coeff k.val * t x ^ k.val) = _
  rw [← Finset.sum_range (fun k => (Lagrange.basis univ t y).coeff k * t x ^ k),
    ← eval_eq_sum_range' hd]
  split_ifs with h
  · subst y
    exact Lagrange.eval_basis_self ht.injOn (mem_univ x)
  · exact Lagrange.eval_basis_of_ne h (mem_univ x)

end OneVariable

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

/-- Bounded multi-indices, one exponent from `0` through `mᵢ - 1` per coordinate. -/
abbrev Exponent (A : ι → Type) [∀ i, Fintype (A i)] := ∀ i, Fin (Fintype.card (A i))

def active (μ : Exponent A) : Finset ι := univ.filter fun i => (μ i).val ≠ 0

/-- The parameter `t` labels abstract letters by distinct real nodes. -/
def coeff (t : ∀ i, A i → ℝ) (h : (∀ i, A i) → ℝ) (μ : Exponent A) : ℝ :=
  ∑ x, h x * ∏ i, dual (t i) (μ i).val (x i)

def evaluate (t : ∀ i, A i → ℝ) (p : Exponent A → ℝ) (x : ∀ i, A i) : ℝ :=
  ∑ μ, p μ * ∏ i, t i (x i) ^ (μ i).val

omit [DecidableEq ι] in
/-- Tensor product of Kronecker deltas. -/
lemma delta_prod {X : ι → Type} [∀ i, DecidableEq (X i)] (x y : ∀ i, X i) :
    (∏ i, if x i = y i then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable (t : ∀ i, A i → ℝ) (ht : ∀ i, Function.Injective (t i))

include ht in
lemma evaluate_coeff (h : (∀ i, A i) → ℝ) (x : ∀ i, A i) : evaluate t (coeff t h) x = h x := by
  unfold evaluate coeff
  simp only [sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  calc
    _ = ∑ y, h y * (if y = x then 1 else 0) := by
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, ← Fintype.prod_sum (fun i (k : Fin (Fintype.card (A i))) =>
        dual (t i) k.val (y i) * t i (x i) ^ k.val), ← delta_prod]
      exact congrArg (h y * ·) (prod_congr rfl fun i _ => dual_eval (t i) (ht i) (x i) (y i))
    _ = _ := by simp

include ht in
lemma coeff_evaluate (p : Exponent A → ℝ) (μ : Exponent A) : coeff t (evaluate t p) μ = p μ := by
  unfold coeff evaluate
  simp only [sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  have localId (i : ι) (ν : Fin (Fintype.card (A i))) :
      ∑ a, t i a ^ ν.val * dual (t i) (μ i).val a = if μ i = ν then 1 else 0 := by
    simpa only [mul_comm, Fin.val_inj] using dual_pow (t i) (ht i) (μ i).val ν
  calc
    _ = ∑ ν, p ν * (if μ = ν then 1 else 0) := by
      apply sum_congr rfl
      intro ν _
      rw [← mul_sum, ← Fintype.prod_sum (fun i (a : A i) =>
        t i a ^ (ν i).val * dual (t i) (μ i).val a), ← delta_prod]
      exact congrArg (p ν * ·) (prod_congr rfl fun i _ => localId i (ν i))
    _ = _ := by simp

/-- The zero polynomial has both degrees zero, including on an empty support. -/
def degree (h : (∀ i, A i) → ℝ) : ℕ :=
  (univ.filter fun μ => coeff t h μ ≠ 0).sup fun μ => ∑ i, (μ i).val

def varDegree (h : (∀ i, A i) → ℝ) : ℕ :=
  (univ.filter fun μ => coeff t h μ ≠ 0).sup fun μ => (active μ).card

variable {B : Type} (f : (∀ i, A i) → B)

def level (b : B) (x : ∀ i, A i) : ℝ := if f x = b then 1 else 0

lemma coeff_level_sum [Fintype B] (r : B → ℝ) (μ : Exponent A) :
    coeff t (r ∘ f) μ = ∑ b, r b * coeff t (level f b) μ := by
  unfold coeff
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset B))]
  simp [level]

lemma exists_level [Fintype B] (r : B → ℝ) {μ : Exponent A}
    (h : coeff t (r ∘ f) μ ≠ 0) : ∃ b, coeff t (level f b) μ ≠ 0 := by
  by_contra! hn
  exact h (by simp [coeff_level_sum, hn])

end MarySensitivity
