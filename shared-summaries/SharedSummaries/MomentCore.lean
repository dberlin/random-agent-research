module

import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SharedSummaries.Moment
open Finset

private lemma mixed_power (x y : ℝ) (j k h : ℕ) (e : j+k = 2*h) :
    x^j*y^k + y^j*x^k ≤ x^(2*h) + y^(2*h) := by
  have sym (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a^j*b^k + b^j*a^k ≤ a^(j+k) + b^(j+k) := by
    rw [pow_add,pow_add]
    rcases le_total a b with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha h j))
        (sub_nonneg.mpr (pow_le_pow_left₀ ha h k))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h j))
        (sub_nonneg.mpr (pow_le_pow_left₀ hb h k))]
  have a := sym |x| |y| (abs_nonneg _) (abs_nonneg _)
  rw [e,← abs_pow,← abs_pow,← abs_pow,← abs_pow,← abs_pow,← abs_pow,
    ← abs_mul,← abs_mul,abs_of_nonneg (pow_mul x 2 h ▸ by positivity : 0 ≤ x^(2*h)),
    abs_of_nonneg (pow_mul y 2 h ▸ by positivity : 0 ≤ y^(2*h))] at a
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans a

/-- Integration by parts on a discrete sign: pair the two opposite
values of one coordinate and estimate the secant of the odd power. -/
private lemma secant (x y d : ℝ) (h : ℕ) (hd : |d| ≤ 1) (he : x-y = 2*d) :
    d*x^(2*h+1) + (-d)*y^(2*h+1) ≤ (2*(h:ℝ)+1)*(x^(2*h) + y^(2*h)) := by
  let A := fun x y : ℝ => ∑ i ∈ range (2*h+1), x^i*y^(2*h-i)
  have eq (u v : ℝ) : A u v * (u-v) = u^(2*h+1) - v^(2*h+1) := by
    simpa [A] using geom_sum₂_mul u v (2*h+1)
  have ha : A x y + A y x ≤ (2*(h:ℝ)+1)*(x^(2*h) + y^(2*h)) := by
    unfold A
    rw [← sum_add_distrib]
    have step (i) (hi : i ∈ range (2*h+1)) := mixed_power x y i (2*h-i) h (by
      have := mem_range.mp hi; omega)
    simpa using sum_le_sum step
  have hi : d^2 ≤ 1 := by nlinarith [abs_le.mp hd]
  calc
    _ = d^2 * (A x y + A y x) := by
      have h₁ := eq x y
      have h₂ := eq y x
      rw [he] at h₁
      rw [show y-x = -(2*d) by linarith] at h₂
      nlinarith only [congrArg (fun u => d*u) h₁,congrArg (fun u => d*u) h₂]
    _ ≤ d^2 * ((2*(h:ℝ)+1)*(x^(2*h) + y^(2*h))) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ ≤ _ := mul_le_of_le_one_left (by rw [pow_mul,pow_mul y]; positivity) hi

variable {α : Type} [Fintype α] {b : ℕ}

lemma flip_moment (s : α → Fin b → ℝ) (flip : Fin b → Equiv.Perm α)
    (hs : ∀ x i, |s x i| ≤ 1)
    (hf : ∀ x i j, s (flip i x) j = if j = i then -s x j else s x j)
    (h : ℕ) : ∑ x, (∑ i, s x i)^(2*h) ≤ (Fintype.card α : ℝ) * (2*(h:ℝ)*b)^h := by
  let Z := fun x => ∑ i, s x i
  have delta (x) (i) : Z x - Z (flip i x) = 2*s x i := by
    unfold Z
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [hf]; ring
    · intro j _ hj; simp [hf,hj]
    · simp
  induction h with
  | zero => simp
  | succ h ih =>
    let f := fun i x => s x i * (Z x)^(2*h+1)
    have term (i) : ∑ x, f i x ≤ (2*(h:ℝ)+1) * ∑ x, (Z x)^(2*h) := by
      have step (x : α) : f i x + f i (flip i x) ≤
          (2*(h:ℝ)+1)*((Z x)^(2*h) + (Z (flip i x))^(2*h)) := by
        unfold f
        rw [hf x i i,ite_eq_left rfl]
        exact secant _ _ _ h (hs x i) (delta x i)
      have hsum := sum_le_sum (s := univ) (fun x _ => step x)
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,Equiv.sum_comp (flip i) (f i),
        Equiv.sum_comp (flip i) (fun x => Z x ^ (2*h))] at hsum
      linarith
    have id (x : α) : (∑ i, s x i)^(2*(h+1)) = ∑ i, f i x := by
      rw [show 2*(h+1) = 2*h+1+1 by omega,pow_succ']
      unfold f Z
      rw [sum_mul]
    rw [sum_congr rfl (fun x _ => id x),sum_comm]
    apply (sum_le_sum (fun i _ => term i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    calc
      _ ≤ (b:ℝ) * ((2*(h:ℝ)+1) * ((Fintype.card α:ℝ)*(2*(h:ℝ)*b)^h)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)
      _ ≤ (b:ℝ) * ((2*((h:ℝ)+1)) * ((Fintype.card α:ℝ)*(2*((h:ℝ)+1)*b)^h)) := by gcongr <;> linarith
      _ = _ := by rw [pow_succ _ h]; ring

#print axioms flip_moment
end SharedSummaries.Moment
