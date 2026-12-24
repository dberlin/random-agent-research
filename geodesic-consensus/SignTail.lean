module

public import Orbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace GeodesicConsensus.SignTail
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def score (x z : Word I) : ℤ := ∑ i, if x i = z i then (1:ℤ) else -1

variable [DecidableEq I]

private lemma mgf (x : Word I) (t : ℝ) :
    (∑ z : Word I, exp (t * score x z)) = (Fintype.card (Word I) : ℝ) * cosh t ^ Fintype.card I := by
  let g (i : I) (b : Bool) := exp (t * (if x i = b then (1:ℝ) else -1))
  have prod (z : Word I) : exp (t * score x z) = ∏ i, g i (z i) := by
    simp only [score,Int.cast_sum,apply_ite Int.cast,Int.cast_one,Int.cast_neg,mul_sum,exp_sum,g]
  have one (i : I) : ∑ b, g i b = 2 * cosh t := by
    cases h : x i <;> simp [g,h,cosh_eq] <;> ring
  simp_rw [prod]
  rw [← Fintype.prod_sum g]
  simp_rw [one]
  simp [mul_pow,Word]

private lemma low {t : ℝ} (ht : 0 < t) (cap : t ≤ 1) : exp (t^2/4) ≤ cosh t := by
  have small : t^2 ≤ 1 := by nlinarith
  have u : exp (t^2/2) ≤ 1 + t^2 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by positivity) (by linarith : t^2/2 < 1))
    apply (div_le_iff₀ (by linarith : 0 < 1-t^2/2)).mpr
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr small)]
  have h := self_le_sinh_iff.mpr ht.le
  apply (sq_le_sq₀ (exp_pos _).le (cosh_pos _).le).mp
  rw [sq,← exp_add,show t^2/4+t^2/4=t^2/2 by ring,cosh_sq]
  nlinarith

private lemma cutoff (u L : ℝ) :
    exp u ≤ exp (L/8) + exp (2*L) * (if L/8 ≤ u then (1:ℝ) else 0) + exp (2*u-2*L) := by
  split
  · rw [mul_one]
    rcases le_total u (2*L) with le|le
    · linarith [exp_le_exp.mpr le,exp_pos (L/8),exp_pos (2*u-2*L)]
    · linarith [exp_le_exp.mpr (show u ≤ 2*u-2*L by linarith),exp_pos (L/8),exp_pos (2*L)]
  · rename_i lt
    rw [mul_zero]
    linarith [exp_le_exp.mpr (le_of_not_ge lt),exp_pos (2*u-2*L)]

/-- Lower tail for the agreement score against a fixed word, under uniform marks. -/
theorem large (x : Word I) {t : ℝ} (ht : 0 < t) (cap : t ≤ 1) (room : 8 ≤ Fintype.card I * t^2) :
    (Fintype.card (Word I) : ℝ) * exp (-2 * (Fintype.card I * t^2)) ≤
      ∑ z : Word I, if Fintype.card I * t / 8 ≤ (score x z : ℝ) then (1:ℝ) else 0 := by
  let L : ℝ := Fintype.card I * t^2
  let N : ℝ := Fintype.card (Word I)
  have big : exp (L/8) + 2 ≤ exp (L/4) := by
    have e : 2 ≤ exp (L/8) := by linarith only [add_one_le_exp (L/8),show 8 ≤ L from room]
    rw [show L/4=L/8+L/8 by ring,exp_add]; nlinarith
  have lower : N * (exp (L/8)+2) ≤ ∑ z, exp (t * score x z) := by
    rw [mgf]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine big.trans ?_
    rw [show L/4 = Fintype.card I * (t^2/4) by unfold L; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (low ht cap) _
  have upper : (∑ z, exp (2*(t * score x z)-2*L)) ≤ N := by
    simp_rw [← mul_assoc,exp_sub,← sum_div,mgf]
    apply (div_le_iff₀ (exp_pos _)).mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show 2*L = Fintype.card I * ((2*t)^2/2) by unfold L; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
  have bound := sum_le_sum (s := univ) fun z _ => cutoff (t * score x z) L
  have test (z : Word I) : L/8 ≤ t * score x z ↔ Fintype.card I * t / 8 ≤ (score x z : ℝ) := by
    rw [show L/8 = t * (Fintype.card I * t / 8) by unfold L; ring,mul_le_mul_iff_right₀ ht]
  simp only [test,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at bound
  rw [show -2 * (Fintype.card I * t^2) = -(2*L) by unfold L; ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),mul_comm _ (exp _)]
  unfold N at lower upper
  linarith only [bound,lower,upper]

end
end GeodesicConsensus.SignTail
