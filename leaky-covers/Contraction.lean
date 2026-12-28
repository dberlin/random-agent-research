module

public import Parity
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Relative to one true leaf, the two possible replies give opposite signed
changes to the same quantity. The next round can choose a different path. -/
namespace LeakyCovers.Locate
open Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J]

def update (w : J → ℝ) (p : J → Bool) (b : Bool) (j : J) :=
  if p j = b then w j else w j / 2

omit [Fintype J] in
lemma update_pos {w : J → ℝ} (hw : ∀ j, 0 < w j) (p : J → Bool) (b : Bool) (j : J) :
    0 < update w p b j := by
  unfold update
  split <;> first | exact hw j | exact half_pos (hw j)

def ratio (w : J → ℝ) (j : J) := ((∑ i, w i) - w j) / w j

private lemma update_ratio (w : J → ℝ) (p : J → Bool) (b : Bool) (j : J) (hw : 0 < w j) :
    ratio (update w p b) j = ratio w j - opposite w p j / (2*w j) +
      (if b = p j then 0 else 1) * (3 * (opposite w p j / (2*w j))) := by
  by_cases h : b = p j
  · have eq : (∑ i, update w p b i) = (∑ i, w i) - opposite w p j / 2 := by
      unfold opposite
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [update, h]; split <;> ring
    rw [ratio, eq, ite_eq_left h, show update w p b j = w j by simp [update,h], ratio]
    ring
  · have eq : (∑ i, update w p b i) = ((∑ i, w i) + opposite w p j) / 2 := by
      unfold opposite
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      have binary : ∀ a b c : Bool, b ≠ c → (a = b ↔ a ≠ c) := by decide
      by_cases e : p i = p j
      · simp [update, e, Ne.symm h]
      · simp [update, (binary _ _ _ h).mpr e, h]
    rw [ratio, eq, ite_eq_right h, show update w p b j = w j / 2 by simp [update, Ne.symm h], ratio]
    field_simp
    ring

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unnormalized expectation; no division by the number of random tapes. -/
theorem contract (w : J → ℝ) (p : J → Bool) (j : J) (hw : ∀ i, 0 < w i)
    (side : (∑ i, w i) - w j ≤ 3 * opposite w p j)
    (S : Finset (I × Bool)) (x : Input I) (test : p j = true ↔ agrees S x) :
    (∑ v : Coins I, ratio (update w p (decide (ask S v x = target S v))) j) ≤
      (Fintype.card (Coins I) : ℝ) * (163/192 * ratio w j) := by
  let N : ℝ := Fintype.card (Coins I)
  let d := opposite w p j / (2*w j)
  have hj := hw j
  have dn : 0 ≤ d := by
    refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
    split <;> first | exact le_rfl | exact (hw i).le
  have sep : ratio w j ≤ 6*d := by
    unfold ratio d
    field_simp
    linarith
  have err : (∑ v : Coins I, if decide (ask S v x = target S v) = p j then (0:ℝ) else 1) ≤ N/32 := by
    cases h : p j with
    | true =>
      have a := test.mp h
      simp only [pass S _ x a, decide_true, ↓reduceIte, sum_const_zero]
      unfold N; positivity
    | false =>
      have a : ¬ agrees S x := fun e => by simpa [h] using test.mpr e
      have eq := false_pass S x a
      simp only [decide_eq_false_iff_not, ite_not]
      unfold N
      linarith
  simp_rw [fun b => update_ratio w p b j hj]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  have nn : 0 ≤ N := Nat.cast_nonneg _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right err (show 0 ≤ 3*d by positivity))).trans ?_
  change N * (ratio w j - d) + N/32 * (3*d) ≤ N * (163/192 * ratio w j)
  linarith [mul_le_mul_of_nonneg_left sep nn]

end
end LeakyCovers.Locate
