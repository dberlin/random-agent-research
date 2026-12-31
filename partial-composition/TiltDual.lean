module

public import TiltSeparation

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

/-- The open ball can touch the subspace. Testing a single coordinate
    at a time gives the closed dual bound without any slack. -/
lemma normalize (U : Submodule ℝ (X → ℝ)) (m : X → ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ f ∈ U, r ≤ ∑ x, |f x-m x|) :
    ∃ g : X → ℝ, (∀ x, |g x| ≤ 1) ∧ (∀ f ∈ U, (∑ x, g x*f x) = 0) ∧
      r ≤ ∑ x, g x*m x := by
  obtain ⟨a,ann,strict⟩ := separate U m h
  let v := ∑ x, a x*m x
  have pos : 0 < v := strict m (by simpa [openBall] using hr)
  have le (x : X) : r * |a x| ≤ v := by
    by_contra! gt
    have pa : 0 < |a x| := pos_of_mul_pos_right (pos.trans gt) hr.le
    have p := abs_pos.mp pa
    let f (y : X) := m y - if x = y then v / a x else 0
    have hit : f ∈ openBall m r := by
      change (∑ y, |m y - (if x = y then v / a x else 0) - m y|) < r
      simp only [sub_right_comm (m _),sub_self,zero_sub,abs_neg,apply_ite abs,abs_zero,
        sum_ite_eq,mem_univ,ite_true,abs_div,abs_of_pos pos]
      exact (div_lt_iff₀ pa).mpr gt
    have contradiction := strict f hit
    simp only [f,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      mul_div_cancel₀ _ p] at contradiction
    exact (lt_irrefl (0:ℝ)) (by simpa only [show (∑ x, a x*m x) = v from rfl,sub_self] using contradiction)
  refine ⟨fun x => r * a x/v,fun x => ?_,fun f hf => ?_,?_⟩
  · rw [abs_div,abs_mul,abs_of_pos pos,abs_of_pos hr,div_le_one pos]
    exact le x
  · simp only [div_mul_eq_mul_div,mul_assoc,← sum_div,← Finset.mul_sum,ann f hf,mul_zero,zero_div]
  · simp only [div_mul_eq_mul_div,mul_assoc,← sum_div,← Finset.mul_sum]
    exact le_of_eq (mul_div_cancel_right₀ r pos.ne').symm

end PartialComposition.ProductLaw.Tilt
