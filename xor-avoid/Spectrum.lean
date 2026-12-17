module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Orthonormal expansion of a planted law against a factored matrix. The
normalization of the transform is built into the orthogonality equation. -/
namespace MissingWord
noncomputable section
open Finset Polynomial
variable {X I U Z : Type} [Fintype X] [Fintype I] [Fintype U] [Fintype Z]

variable (W : I → X → ℝ)

def project (f : X → ℝ) (i : I) : ℝ := ∑ x, W i x * f x

def coeff (A B : U → X → ℝ) (i : I) : ℝ := ∑ u, project W (A u) i * project W (B u) i

def pair (A B : U → X → ℝ) (x y : X) := ∑ u, A u x * B u y

def kernel (t : I → ℝ) (x y : X) := ∑ i, W i x * W i y * t i

omit [Fintype I] in
private theorem expand (f g : X → ℝ) (i : I) :
    project W f i * project W g i = ∑ x, ∑ y, W i x * W i y * (f x * g y) := by
  unfold project
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem diagonalize (t : I → ℝ) (A B : U → X → ℝ) :
    ∑ x, ∑ y, kernel W t x y * pair A B x y = ∑ i, coeff W A B i * t i := by
  unfold kernel coeff pair
  simp only [sum_mul]
  rw [show (∑ x, ∑ y, ∑ i, W i x * W i y * t i * ∑ u, A u x * B u y) =
    ∑ i, ∑ x, ∑ y, W i x * W i y * t i * ∑ u, A u x * B u y from by
      rw [sum_comm (s := (univ : Finset I))]
      exact sum_congr rfl fun x _ => sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [expand, sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset U))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset U))]
  exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by ring

variable [DecidableEq X] (μ : X → ℝ)

def Ortho : Prop := ∀ x y, ∑ i, W i x * W i y = if x = y then μ x else 0

private theorem energy (o : Ortho W μ) (f : X → ℝ) :
    ∑ i, project W f i * project W f i = ∑ x, μ x * (f x * f x) := by
  simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  unfold Ortho at o
  simp [← sum_mul, o, ite_mul]

theorem spectral_budget (o : Ortho W μ) (A B : U → X → ℝ) {G : ℝ}
    (a : ∑ u, ∑ x, μ x * (A u x * A u x) ≤ G)
    (b : ∑ u, ∑ x, μ x * (B u x * B u x) ≤ G) : ∑ i, |coeff W A B i| ≤ G := by
  have hs (u : U) : ∑ i, |project W (A u) i * project W (B u) i| ≤
      ((∑ x, μ x * (A u x * A u x)) + (∑ x, μ x * (B u x * B u x))) / 2 := by
    rw [← energy W μ o, ← energy W μ o, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun i _ => ?_
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (project W (A u) i + project W (B u) i)]
    · nlinarith [sq_nonneg (project W (A u) i - project W (B u) i)]
  unfold coeff
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun u _ => hs u).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  linarith

/-- Sum of the low-support modes. Each mode is itself a univariate polynomial. -/
def truncate (d : ℕ) (support : I → ℕ) (c : Z → I → ℝ) (t : Z → I → ℝ[X]) :=
  ∑ z, ∑ i, if support i ≤ d then (c z i) • t z i else 0

theorem truncate_degree (d : ℕ) (support : I → ℕ) (c : Z → I → ℝ) (t : Z → I → ℝ[X])
    (deg : ∀ z i, (t z i).natDegree ≤ support i) :
    (truncate d support c t).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro z _
  apply natDegree_sum_le_of_forall_le
  intro i _
  split
  · next h => exact (natDegree_smul_le _ _).trans ((deg z i).trans h)
  · simp

theorem truncate_error (d : ℕ) (support : I → ℕ) (c : Z → I → ℝ) (t : Z → I → ℝ[X])
    {G ρ x : ℝ} (hρ : 0 ≤ ρ) (cost : ∀ z, ∑ i, |c z i| ≤ G)
    (tail : ∀ z i, d < support i → |(t z i).eval x| ≤ ρ) :
    |(truncate d support c t).eval x - ∑ z, ∑ i, c z i * (t z i).eval x| ≤
      Fintype.card Z * (G * ρ) := by
  unfold truncate
  simp only [eval_finsetSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost z) hρ)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : support i ≤ d
  · simp only [ite_eq_left h, eval_smul, smul_eq_mul, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) hρ
  · simp only [ite_eq_right h, eval_zero, zero_sub, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (tail z i (not_le.mp h)) (abs_nonneg _)

#print axioms diagonalize
#print axioms spectral_budget
#print axioms truncate_degree
#print axioms truncate_error
end
end MissingWord
