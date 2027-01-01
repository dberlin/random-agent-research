module

public import PromiseCodeScores

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

omit [Nonempty I] in
lemma corr_symm (u v : I → ℝ) : corr u v = corr v u := by
  simp only [corr,mul_comm]

omit [Nonempty I] in
lemma combination (v : A → I → ℝ) (x : A → ℝ) (t : I → ℝ) :
    corr (fun i => ∑ a, x a * v a i) t = ∑ a, x a * corr (v a) t := by
  simp only [corr,sum_mul,← mul_div_assoc,← sum_div,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Nonempty I] in
lemma pair_estimate (v : A → I → ℝ) (x : A → ℝ)
    (bound : ∀ a, ∑ b, |corr (v a) (v b)| ≤ 2) :
    corr (fun i => ∑ a, x a * v a i) (fun i => ∑ a, x a * v a i) ≤ 2 * ∑ a, (x a)^2 := by
  let T := fun a b => x a ^ 2 * |corr (v a) (v b)|
  have cap : ∑ a, ∑ b, T a b ≤ 2 * ∑ a, (x a)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    unfold T
    rw [← mul_sum,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (bound a) (sq_nonneg _)
  rw [combination]
  calc
    _ ≤ ∑ a, ∑ b, (T a b + T b a)/2 := by
      apply sum_le_sum
      intro a _
      rw [corr_symm,combination,mul_sum]
      apply sum_le_sum
      intro b _
      unfold T
      rw [corr_symm (v b) (v a)]
      have z : |x a| * |x b| ≤ ((x a)^2+(x b)^2)/2 := by
        nlinarith [sq_nonneg (|x a|-|x b|),sq_abs (x a),sq_abs (x b)]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_right z (abs_nonneg (corr (v a) (v b)))]
    _ ≤ _ := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun a b => T b a)]
      linarith only [cap]

omit [Nonempty I] in
lemma complete_square (u v : I → ℝ) : 4 * corr u v ≤ corr u u + 4 * corr v v := by
  unfold corr
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  linarith only [sq_nonneg (u i-2*v i)]

omit [Nonempty I] in
theorem bessel (v : A → I → ℝ) (t : I → ℝ) (norm : corr t t ≤ 1)
    (bound : ∀ a, ∑ b, |corr (v a) (v b)| ≤ 2) : ∑ a, corr (v a) t ^ 2 ≤ 2 := by
  let x := fun a => corr (v a) t
  let u := fun i => ∑ a, x a * v a i
  have eq : corr u t = ∑ a, (x a)^2 := by
    unfold u
    rw [combination]
    simp only [x,sq]
  have cap : corr u u ≤ 2 * ∑ a, (x a)^2 := pair_estimate v x bound
  change ∑ a, (x a)^2 ≤ 2
  linarith only [complete_square u t,eq,cap,norm]

end PartialComposition.Unbounded.PromiseCode
