module

public import CubeDegree
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open Finset
open scoped Matrix
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- A joint pure state's amplitudes are indexed by the two local bases.
    The real scalar product retains both real and imaginary coordinates. -/
def pair (v w : Matrix A B ℂ) :=
  ∑ i, ∑ j, ((v i j).re * (w i j).re + (v i j).im * (w i j).im)

def mass (v : Matrix A B ℂ) := pair v v

lemma mass_eq (v : Matrix A B ℂ) : mass v = ∑ i, ∑ j, Complex.normSq (v i j) := by
  simp only [mass,pair,Complex.normSq_apply]

lemma pair_flip (v w : Matrix A B ℂ) : pair vᵀ wᵀ = pair v w := by
  simp only [pair,Matrix.transpose_apply]
  exact sum_comm

lemma mass_flip (v : Matrix A B ℂ) : mass vᵀ = mass v := pair_flip v v

lemma pair_symm (v w : Matrix A B ℂ) : pair v w = pair w v := by
  simp only [pair,mul_comm]

lemma young (v w : Matrix A B ℂ) : 2 * pair v w ≤ mass v + mass w := by
  simp only [mass,pair,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg ((v i j).re - (w i j).re),sq_nonneg ((v i j).im - (w i j).im)]

lemma pair_sum {T : Type} [Fintype T] (v : T → Matrix A B ℂ) (w : Matrix A B ℂ) :
    pair (∑ t, v t) w = ∑ t, pair (v t) w := by
  unfold pair
  rw [sum_comm (f:=fun t i => ∑ j, ((v t i j).re * (w i j).re + (v t i j).im * (w i j).im))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f:=fun t j => (v t i j).re * (w i j).re + (v t i j).im * (w i j).im)]
  simp only [Matrix.sum_apply,Complex.re_sum,Complex.im_sum,sum_mul,sum_add_distrib]

private lemma trace (v w : Matrix A B ℂ) : pair v w = ∑ j, ((vᴴ * w) j j).re := by
  unfold pair
  rw [sum_comm]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

lemma move_left (U : Matrix C A ℂ) (v : Matrix A B ℂ) (w : Matrix C B ℂ) :
    pair (U * v) w = pair v (Uᴴ * w) := by
  rw [trace,trace,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma move_right (U : Matrix C B ℂ) (v : Matrix A B ℂ) (w : Matrix A C ℂ) :
    pair (v * Uᵀ) w = pair v (w * Uᴴᵀ) := by
  rw [← pair_flip (v * Uᵀ),← pair_flip v,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.transpose_transpose,move_left]

end PartialComposition.Pattern.Entangled
