import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite uniform averages. All restrictions are averaged before conditioning on success. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Cube (I : Type) := I → Bool

def bit (a : Bool) : ℝ := if a then 1 else -1

def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by unfold ind; split <;> split <;> grind
lemma sum_ind (s : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ s, ind (p i)) = (s.filter p).card := by
  simp only [ind, ← sum_boole]; congr!
lemma avg_ind (p : I → Prop) [DecidablePred p] :
    (𝔼 i, ind (p i)) = ((univ.filter p).card : ℝ) / Fintype.card I := by
  rw [Fintype.expect_eq_sum_div_card, sum_ind]
lemma bool_avg (f : Bool → ℝ) : (𝔼 a, f a) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]; norm_num

/-- Rerandomising any fixed set of positions preserves the uniform law. -/
def fill (S : Finset I) (x y : I → J) : I → J := fun i => if i ∈ S then y i else x i
lemma avg_fill [Nonempty J] (S : Finset I) (f : (I → J) → ℝ) :
    (𝔼 x, 𝔼 y, f (fill S x y)) = 𝔼 x, f x := by
  let swap := fun p : (I → J) × (I → J) => (fill S p.1 p.2, fill S p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p; ext i <;> by_cases h : i ∈ S <;> simp [swap, fill, h]
  have h := Fintype.expect_bijective swap inv.bijective
    (fun p => f (fill S p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

lemma avg_coord [Nonempty J] [DecidableEq I] (i : I) (f : (I → J) → ℝ) :
    (𝔼 x, 𝔼 a, f (Function.update x i a)) = 𝔼 x, f x := by
  let swap := fun p : (I → J) × J => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have h := Fintype.expect_bijective swap inv.bijective
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

def lin (w : I → ℝ) (x : Cube I) := ∑ i, w i * bit (x i)
def mass (w : I → ℝ) := ∑ i, (w i)^2
lemma mass_nn (w : I → ℝ) : 0 ≤ mass w := sum_nonneg fun _ _ => sq_nonneg _
lemma lin_update [DecidableEq I] (w : I → ℝ) (x : Cube I) (i : I) (a : Bool) :
    lin w (Function.update x i a) = lin w x - w i * bit (x i) + w i * bit a := by
  unfold lin
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => w j * bit (x j)) (mem_univ i)]
  simp only [Function.update_self, add_sub_cancel_left, add_comm]
  congr 1
  apply sum_congr rfl; intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma lin_sq (w : I → ℝ) : (𝔼 x, (lin w x)^2) = mass w := by
  have term (i : I) : (𝔼 x, w i * bit (x i) * lin w x) = (w i)^2 := by
    rw [← avg_coord i]
    simp_rw [bool_avg, Function.update_self, lin_update]
    have e (x : Cube I) : (w i * bit true * (lin w x - w i * bit (x i) + w i * bit true) +
        w i * bit false * (lin w x - w i * bit (x i) + w i * bit false))/2 = (w i)^2 := by
      simp [bit]; ring
    simp_rw [e]; exact Fintype.expect_const _
  have h (x : Cube I) : (lin w x)^2 = ∑ i, w i * bit (x i) * lin w x := by
    rw [← sum_mul, sq]; rfl
  simp_rw [h]; rw [expect_sum_comm]; simp_rw [term]; rfl

lemma lin_exp (w : I → ℝ) (r : ℝ) :
    (𝔼 x, exp (r * lin w x)) ≤ exp (r^2 * mass w / 2) := by
  have eq : (𝔼 x, exp (r * lin w x)) = ∏ i, cosh (r*w i) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [lin, mul_sum, Real.exp_sum, ← mul_assoc]
    rw [← Fintype.prod_sum (fun i a => exp (r*w i * bit a))]
    simp only [Cube, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Fintype.sum_bool, bit, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Real.cosh_eq,
      prod_div_distrib, prod_const, card_univ]
  have m : r^2 * mass w / 2 = ∑ i, (r*w i)^2 / 2 := by
    simp [mass, mul_pow, mul_sum, div_eq_mul_inv, sum_mul]
  rw [eq, m, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) (fun _ _ => cosh_le_exp_half_sq _)

lemma lin_tail (w : I → ℝ) (t : ℝ) (ht : 0 < t) :
    (𝔼 x, ind (t * √(mass w) < |lin w x|)) ≤ 2 * exp (-(t^2)/2) := by
  have hm := mass_nn w
  rcases hm.eq_or_lt with hz | hp
  · have h (i : I) : w i = 0 := by
      have a : (w i)^2 ≤ mass w := single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i)
      nlinarith
    simp [← hz, lin, h, ind]; positivity
  let r := t / √(mass w)
  have hr : 0 < r := by unfold r; positivity
  have er : r * (t * √(mass w)) = t^2 := by unfold r; field_simp
  have hr2 : r^2 * mass w = t^2 := by unfold r; rw [div_pow, Real.sq_sqrt hm]; field_simp
  have term (x : Cube I) : exp (t^2) * ind (t * √(mass w) < |lin w x|) ≤
      exp (r * lin w x) + exp (-r * lin w x) := by
    unfold ind; split
    · rename_i a; rw [mul_one]
      rcases lt_abs.mp a with p|p
      · exact (exp_le_exp.mpr (er ▸ mul_le_mul_of_nonneg_left p.le hr.le : t^2 ≤ r * lin w x)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
        nlinarith [mul_le_mul_of_nonneg_left p.le hr.le]
    · rw [mul_zero]; positivity
  have a := expect_le_expect (s := univ) (fun x _ => term x)
  rw [← mul_expect, expect_add_distrib] at a
  have h := a.trans (add_le_add (lin_exp w r) (lin_exp w (-r)))
  rw [neg_sq, hr2] at h
  apply le_of_mul_le_mul_left _ (exp_pos (t^2))
  rw [mul_left_comm, ← Real.exp_add, show t^2 + -(t^2)/2 = t^2/2 by ring, two_mul]
  exact h

#print axioms lin_tail
end Wire
