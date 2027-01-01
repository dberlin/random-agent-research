module

public import PachRefineMomentSlice

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real

structure Margin (x s f l b A u : ℝ) : Prop where
  xp : 1 ≤ x
  ap : 0 ≤ A
  au : A ≤ 1/4
  up : 0 < u
  uu : u ≤ 1/2
  first : (A+2*u)*x + 400 ≤ (f-s/2)*x
  extra : (A+2*u)*x + 400 ≤ (b-s)*x
  second : 2*u*x + 400 ≤ (l-s/2)*x

namespace Margin
variable {x s f l b A u : ℝ} (margin : Margin x s f l b A u)
include margin

lemma first_payment {p j m t : ℝ} (pn : 0 ≤ p) (jn : 0 ≤ j) (tn : 0 ≤ t)
    (small : u*m ≤ p+j) :
    A*x*(p+j+t)+u^2*x*(m+(p+j))-2*x*t ≤
      ((f-s/2)*p+(b-s)*j)*x-400*(p+j)-t := by
  have first := mul_le_mul_of_nonneg_right margin.first pn
  have extra := mul_le_mul_of_nonneg_right margin.extra jn
  have xn := zero_le_one.trans margin.xp
  have un := margin.up.le
  have left := mul_le_mul_of_nonneg_left small (mul_nonneg un xn)
  have right := mul_le_mul_of_nonneg_right margin.uu (mul_nonneg (mul_nonneg un xn) (add_nonneg pn jn))
  have tail := mul_le_mul_of_nonneg_right margin.au (mul_nonneg xn tn)
  linarith only [first,extra,left,right,tail,mul_le_mul_of_nonneg_right margin.xp tn,tn,
    mul_nonneg (mul_nonneg un xn) (add_nonneg pn jn)]

lemma second_payment {p j m t : ℝ} (pn : 0 ≤ p) (jn : 0 ≤ j) (mn : 0 ≤ m) (tn : 0 ≤ t)
    (big : p+j ≤ u*m) :
    A*x*(p+2*j+t)+u^2*x*(m+m)-2*x*t ≤ (l-s/2)*m*x-400*m-t := by
  have xn := zero_le_one.trans margin.xp
  have un := margin.up.le
  have cost := mul_le_mul_of_nonneg_right margin.au
    (mul_nonneg xn (by linarith only [pn,jn,tn] : 0 ≤ p+2*j+t))
  have save := mul_le_mul_of_nonneg_right margin.second mn
  have low := mul_le_mul_of_nonneg_right margin.uu (mul_nonneg (mul_nonneg un xn) mn)
  linarith only [save,cost,low,mul_le_mul_of_nonneg_left big xn,mul_nonneg xn pn,
    mul_le_mul_of_nonneg_right margin.xp tn,tn,mul_nonneg (mul_nonneg un xn) mn]

end Margin

lemma small_count {d n : ℕ} {x : ℝ} (hx : 688 ≤ x) (size : x*n ≤ 344*d) : 2*n ≤ d := by
  have h : (2:ℝ)*n ≤ d := by
    linarith only [size,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h

end PachSelection.Refine
