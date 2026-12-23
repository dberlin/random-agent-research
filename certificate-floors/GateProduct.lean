import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted certificate inequality at an arbitrary gate, with no ordering
or genericity of the price ratios. Coordinates can have different prices for
the two values. -/
namespace Floors
open Finset Real
noncomputable section
variable {I : Type*} [Fintype I]

/-- Agreement on S suffices to determine the output at x. -/
def Forces (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

/-- A formulation uniform over all lower bounds for each color. In particular
one may take the minimum over that color's certificates. -/
def Lower (f : (I → Bool) → Bool) (w : I → Bool → ℝ) (c : Bool → ℝ) :=
  ∀ x S, Forces f x S → c (f x) ≤ ∑ i ∈ S, w i (x i)

def geometric (w : I → Bool → ℝ) (i : I) := √(w i false * w i true)

theorem gate_product (f : (I → Bool) → Bool) (w : I → Bool → ℝ) (c : Bool → ℝ)
    (hw : ∀ i b, 0 < w i b) (hc : ∀ b, 0 ≤ c b) (lo : Lower f w c) :
    c false * c true ≤ (∑ i, geometric w i)^2 := by
  classical
  let x := fun i => decide (w i true ≤ w i false)
  let a := fun i => w i (x i)
  let g := geometric w
  let W := ∑ i, g i
  let C := c (f x)
  have ap (i) : 0 < a i := hw _ _
  have gp (i) : 0 < g i := sqrt_pos.mpr (mul_pos (hw i false) (hw i true))
  have ge (i) : g i ^ 2 = w i false * w i true :=
    sq_sqrt (mul_pos (hw i false) (hw i true)).le
  have cheap (i) (b : Bool) : a i ≤ w i b := by
    unfold a x
    cases b <;> by_cases e : w i true ≤ w i false <;> simp [e]; linarith
  have small (i) : a i ≤ g i := by
    have h := mul_le_mul (cheap i false) (cheap i true) (ap i).le (hw i false).le
    nlinarith [ap i, gp i, ge i]
  have full (y) : c (f y) ≤ ∑ i, w i (y i) := lo y univ fun z hz =>
    congrArg f (funext fun i => hz i (mem_univ i))
  have cw : C ≤ W := (full x).trans (sum_le_sum fun i _ => small i)
  have eq : c false * c true = C * c (!f x) := by
    unfold C; cases f x <;> simp [mul_comm]
  rw [eq]
  rcases (hc (f x)).eq_or_lt with hz | hp
  · unfold C; rw [← hz,zero_mul]; exact sq_nonneg _
  change 0 < C at hp
  have wp : 0 < W := hp.trans_le cw
  let S := univ.filter fun i => W * a i < C * g i
  have cut : (∑ i ∈ S, a i) < C := by
    rcases S.eq_empty_or_nonempty with e | ne
    · simpa [e] using hp
    apply lt_of_mul_lt_mul_left _ wp.le
    rw [mul_sum, mul_comm W C]
    calc
      _ < ∑ i ∈ S, C * g i := sum_lt_sum_of_nonempty ne fun i hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, C * g i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => mul_nonneg hp.le (gp i).le
      _ = _ := (mul_sum _ _ _).symm
  have no : ¬ Forces f x S := fun h => cut.not_ge (lo x S h)
  unfold Forces at no
  push Not at no
  obtain ⟨y,agree,opp⟩ := no
  have flip : f y = !f x := by cases ex : f x <;> cases ey : f y <;> simp_all only
    [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
  have cap (i) : C * w i (y i) ≤ W * g i := by
    by_cases e : y i = x i
    · rw [e]; exact mul_le_mul cw (small i) (ap i).le wp.le
    have outside : i ∉ S := fun hi => e (agree i hi)
    have h : C * g i ≤ W * a i := le_of_not_gt fun hh => outside (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have prod : w i (y i) * a i = g i ^ 2 := by
      rw [ge]; unfold a
      cases ex : x i <;> cases ey : y i <;> simp [ex,ey] at e ⊢; ring
    apply le_of_mul_le_mul_right _ (ap i)
    calc
      _ = C * g i * g i := by rw [mul_assoc, prod, sq, mul_assoc]
      _ ≤ W * a i * g i := mul_le_mul_of_nonneg_right h (gp i).le
      _ = _ := by ring
  rw [← flip]
  calc
    _ ≤ C * ∑ i, w i (y i) := mul_le_mul_of_nonneg_left (full y) hp.le
    _ = ∑ i, C * w i (y i) := mul_sum _ _ _
    _ ≤ ∑ i, W * g i := sum_le_sum fun i _ => cap i
    _ = _ := by rw [← mul_sum]; exact (sq W).symm

end
end Floors
