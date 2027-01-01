module

public import PromiseGuardMass

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype I] [Nonempty I]

/-- Sign words and a cube input obey the same two-point correlation
inequality even for non-Boolean scores in [-1,1]. -/
private lemma oriented (u v : Cube I) (y : I → ℝ) (unit : ∀ i, |y i| ≤ 1)
    (s t : Bool) :
    sgn s * corr (fun i => bit i u) y + sgn t * corr (fun i => bit i v) y ≤
      1 + sgn s * sgn t * corr (fun i => bit i u) (fun i => bit i v) := by
  have single (i : I) : sgn s * (bit i u*y i) + sgn t * (bit i v*y i) ≤
      1 + sgn s * sgn t * (bit i u*bit i v) := by
    have b := abs_le.mp (unit i)
    unfold bit
    cases s <;> cases t <;> cases u i <;> cases v i <;> norm_num [sgn] <;> linarith
  have h := sum_le_sum (s:=univ) (fun i _ => single i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← mul_sum] at h
  have pos : (0:ℝ) < Fintype.card I := by positivity
  have z := div_le_div_of_nonneg_right h pos.le
  simpa only [corr,add_div,div_self pos.ne',mul_div_assoc] using z

private lemma sign_choice (x : ℝ) : ∃ b : Bool, sgn b * x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨true,by simp [sgn,abs_of_nonneg h]⟩
  exact ⟨false,by simp [sgn,abs_of_neg (not_le.mp h)]⟩

theorem unique (c : A → Cube I) (y : I → ℝ) (unit : ∀ i, |y i| ≤ 1)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ 1/10) {a b : A}
    (ha : 4/5 < |corr (word c a) y|) (hb : 4/5 < |corr (word c b) y|) : a = b := by
  by_contra ne
  obtain ⟨s,hs⟩ := sign_choice (corr (word c a) y)
  obtain ⟨t,ht⟩ := sign_choice (corr (word c b) y)
  have h : sgn s*corr (word c a) y + sgn t*corr (word c b) y ≤
      1+sgn s*sgn t*corr (word c a) (word c b) := oriented (c a) (c b) y unit s t
  rw [hs,ht] at h
  have w := le_abs_self (sgn s*sgn t*corr (word c a) (word c b))
  rw [abs_mul,abs_mul,abs_sgn,abs_sgn,one_mul,one_mul] at w
  linarith only [ha,hb,h,w,coh a b ne]

end PartialComposition.PromiseGuard
