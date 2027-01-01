module

public import PachRefineMomentHigh
public import PachRefineMomentLift

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset

structure Policy (d : ℕ) (x f l a b s u c beta τ : ℝ) : Prop where
  hd : 2 ≤ d
  hx : 688 ≤ x
  fp : 1/8 ≤ f
  fu : f ≤ 1
  lp : 1/16 ≤ l
  lf : l ≤ f
  ap : 0 < a
  sn : 0 ≤ s
  gap : 1/8 ≤ b-s/2
  margin : Margin x s f l b (a/c) u
  bp : 0 < beta
  bu : beta ≤ 1/2
  tp : exp (-x) ≤ τ
  tu : τ ≤ 1
  identity : c = 1-1/(d:ℝ)^8
  tiny : 20*exp (-x) ≤ 1
  cheap : 10*exp (-x)^2 ≤ exp (-s*x)/2
  room : log (4*τ)+2*l*x+6 ≤ -2*b*x
  bottom : 0 ≤ 1.5*x+2*(-a*x)+log τ
  missing : 3 ≤ 2*(1-a)*x+5*(-a*x)+log τ
  narrow : 4 ≤ u^2*x
  tail : x*exp (-s*x) ≤ exp (-a*x)
  clip : beta*(3*(a*x)) ≤ exp (-a*x)
  reserve : exp (-(exp (-a*x))) ≤ c

namespace Policy
variable {d : ℕ} {x f l a b s u c beta τ : ℝ} (p : Policy d x f l a b s u c beta τ)
include p

lemma dim : 0 < d := by have := p.hd; omega
lemma xp : 0 < x := by linarith only [p.hx]
lemma cp : 0 < c := (exp_pos _).trans_le p.reserve
lemma cu : c ≤ 1 := by rw [p.identity]; exact sub_le_self _ (by positivity)
lemma small : 10*exp (-x)^2 < 1 := by nlinarith only [p.tiny,exp_pos (-x)]
lemma du : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr p.xp.le)
lemma lu : exp (-a*x) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
  (neg_nonpos.mpr p.ap.le) p.xp.le)

lemma cutoff {m : ℕ} (size : x*m ≤ 32*d) : d*beta ≤ d-(m:ℝ) := by
  have n : (m:ℝ)*688 ≤ 32*d := by
    linarith only [size,mul_le_mul_of_nonneg_right p.hx (Nat.cast_nonneg (α := ℝ) m)]
  have dp : (0:ℝ) ≤ d := Nat.cast_nonneg _
  linarith only [n,dp,mul_le_mul_of_nonneg_left p.bu dp]

lemma payment {m j t : ℕ} (F r : ℝ) :
    let lam := exp (-a*x)
    let G := 2*(F+(a/c*x*r+u^2*x*((m:ℝ)+j)-2*x*(d*exp (-s*x))))+2*(1-a)*t*x-2*d*lam
    2*(F+(u^2/2*m*x-7*d*lam))+3*((m:ℝ)+j+t+d*lam) ≤
      net d m G lam beta c+t*(5*log lam+log τ)+2*log lam*(r/c) := by
  dsimp only [net]
  rw [log_exp]
  have dp : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have fee := log_le_log (exp_pos _) p.reserve
  rw [log_exp] at fee
  have shift : a/c*x*r = a*x*(r/c) := by ring
  rw [shift]
  linarith only [mul_le_mul_of_nonneg_left fee dp,mul_le_mul_of_nonneg_left p.clip dp,
    mul_le_mul_of_nonneg_left p.tail dp,mul_le_mul_of_nonneg_right p.missing (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right p.narrow (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right p.narrow (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j,mul_nonneg dp (exp_pos (-a*x)).le]

end Policy
end PachSelection.Refine
