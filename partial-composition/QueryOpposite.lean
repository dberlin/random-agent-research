module

public import QueryComparison

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I Y B : Type} [Fintype I] [Fintype Y] [Fintype B]
  {μ : Cube I → ℝ} {δ : ℝ} {f : Promise (Cube I)}

def Heavy (T : Transfer I Y μ δ) (f : Promise (Cube I)) (b : Bool) :=
  39/40 ≤ ∑ y, if f (T.word y) = some b then T.row y else 0

private lemma required (hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1) (hd : 0 ≤ δ)
    {ψ : State I B} {t : ℕ} (reach : Reach I B t ψ) {color : Basis I B → Bool}
    (correct : ∀ x b, f x = some b → 2/3 ≤ probability color (ψ x) b)
    {T : Transfer I Y μ δ} {b : Bool} (heavy : Heavy T f b) :
    13/5 ≤ 20 * (((t:ℝ)+1)^2 * δ) + 5 * (∑ x, μ x * probability color (ψ x) b) := by
  have accepted : (2/3) * (39/40) ≤ ∑ y, T.row y * probability color (ψ (T.word y)) b := by
    refine (mul_le_mul_of_nonneg_left heavy (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    split
    · rename_i e
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (correct _ _ e) (T.nonneg _)
    · rw [mul_zero]
      exact mul_nonneg (T.nonneg _) (probability_nonneg ..)
  linarith only [accepted,success T ψ color b,progress T hμ total hd reach]

/-- A direct, rectangular adversary comparison. The two row distributions
    need not be disjoint and no worst-case protocol is supplied externally.
    The starting distribution μ is the same on the two sides. -/
theorem opposite {Z : Type} [Fintype Z] (hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
    (hd : 0 ≤ δ) {P : Transfer I Y μ δ} {Q : Transfer I Z μ δ}
    (yes : Heavy P f true) (no : Heavy Q f false) {t : ℕ} (algorithm : Computes f t) :
    1 ≤ 200 * (((t:ℝ)+1)^2 * δ) := by
  obtain ⟨B,inst,ψ,color,reach,correct⟩ := algorithm
  have all : (∑ x, μ x * probability color (ψ x) true) +
      (∑ x, μ x * probability color (ψ x) false) = 1 := by
    simp only [← sum_add_distrib,← mul_add,probability_sum,reach.normalized,mul_one,total]
  linarith only [all,required hμ total hd reach correct yes,required hμ total hd reach correct no]

/-- The query minimum of the project's complex bit-query machine, with
    arbitrary finite workspace and input-independent unitaries. -/
theorem price {Z : Type} [Fintype Z] (hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
    (hd : 0 ≤ δ) {P : Transfer I Y μ δ} {Q : Transfer I Z μ δ}
    (yes : Heavy P f true) (no : Heavy Q f false) {n L : ℕ}
    (small : δ * (n:ℝ)^2 ≤ (L:ℝ)^2) : n ≤ 15 * (queries f+1) * L := by
  have h := opposite hμ total hd yes no (Nat.find_spec (exists_protocol f))
  have q : (n:ℝ) ≤ 15 * ((queries f:ℝ)+1) * L := by
    apply le_of_sq_le_sq _ (by positivity)
    have step := mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))
    change (1:ℝ)*n^2 ≤ 200 * (((queries f:ℝ)+1)^2 * δ) * n^2 at step
    nlinarith only [step,mul_le_mul_of_nonneg_left small (sq_nonneg ((queries f:ℝ)+1)),
      sq_nonneg (((queries f:ℝ)+1)*L)]
  exact_mod_cast q

end PartialComposition.Quantum.Comparison
