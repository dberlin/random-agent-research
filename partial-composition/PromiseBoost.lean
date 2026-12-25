module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open scoped Classical
noncomputable section

/-- The odd cubic takes the same value `1-ε²` at both endpoints `1±ε`. -/
private theorem cubic_error {ε t : ℝ} (he : ε≤1) (ht : |t-1|≤ε) :
    |((3+ε^2)*t-t^3)/2-1|≤ε^2 := by
  have hx : (t-1)^2≤ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have bounds := abs_le.mp ht
  have h0 : 0≤t+2 := by linarith
  have h2 : 0≤2-t := by linarith
  rw [abs_le]; constructor
  · linarith only [mul_nonneg h0 (sub_nonneg.mpr hx)]
  · linarith only [mul_nonneg h0 (sq_nonneg (t-1)),mul_nonneg h2 (sq_nonneg ε)]

variable {B Ω : Type} [Fintype B] [Fintype Ω] {ε δ : ℝ}

theorem promise_boost (A : Bits B Ω) (g : Promise Ω) (lo : 0 ≤ ε) (hi : ε ≤ 1) (cost : ε^2 ≤ δ) :
    udeg A g δ ≤ 3 * udeg A g ε := by
  obtain ⟨p,hp,e⟩ := udeg_spec A g lo
  apply udeg_le (p:=fun z => ((3+ε^2)*p z-p z^3)/2)
  refine ⟨(((hp.mono (Nat.le_mul_of_pos_left _ (by decide : 0<3))).smul _).sub (hp.pow 3)).div _,?_⟩
  intro z w hz
  apply le_trans _ cost
  have a := e z w hz
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false] at a ⊢
  · have b : |-p z-1|≤ε := by rw [show -p z-1=-(p z- -1) by ring,abs_neg]; exact a
    rw [← abs_neg,show -(((3+ε^2)*p z-p z^3)/2- -1)=
      ((3+ε^2)*(-p z)-(-p z)^3)/2-1 by ring]
    exact cubic_error hi b
  · exact cubic_error hi a

#check promise_boost
#print axioms promise_boost
end
end PartialComposition.Unbounded
