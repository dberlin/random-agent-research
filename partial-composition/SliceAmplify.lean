module
public import SliceGap
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

/-- The odd cubic takes the same value `1-ε²` at both endpoints `1±ε`. -/
private theorem slice_cubic_error {ε t : ℝ} (he : ε≤1) (ht : |t-1|≤ε) :
    |((3+ε^2)*t-t^3)/2-1|≤ε^2 := by
  have hx : (t-1)^2≤ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have bounds := abs_le.mp ht
  have h0 : 0≤t+2 := by linarith
  have h2 : 0≤2-t := by linarith
  rw [abs_le]; constructor
  · linarith only [mul_nonneg h0 (sub_nonneg.mpr hx)]
  · linarith only [mul_nonneg h0 (sq_nonneg (t-1)),mul_nonneg h2 (sq_nonneg ε)]

variable {κ : Type} [Fintype κ] {m : ℕ}

/-- One cubic step reduces the inverse square-root error to the summation scale. -/
theorem slice_amplify (hm : 1≤m) (g : Promise (Cube κ)) :
    udeg (ordinary κ) g (1/(6*m)) ≤ 3 * udeg (ordinary κ) g (1 / Real.sqrt (6*m)) := by
  have h1 : (1:ℝ)≤m := by exact_mod_cast hm
  let ε : ℝ := 1 / Real.sqrt (6*m)
  have esq : ε^2=1/(6*m) := by
    unfold ε; rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  have he : ε≤1 := by
    have mp : (0:ℝ)<m := by linarith
    have : ε^2≤1 := by rw [esq,div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg (ε-1)]
  obtain ⟨p,hp,e⟩ := udeg_spec (ordinary κ) g (show 0≤ε by unfold ε; positivity)
  apply udeg_le (p:=fun z => ((3+ε^2)*p z-p z^3)/2)
  refine ⟨(((hp.mono (Nat.le_mul_of_pos_left _ (by decide : 0<3))).smul _).sub (hp.pow 3)).div _,?_⟩
  intro z w hz
  have a := e z w hz
  rw [← esq]
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false] at a ⊢
  · have b : |-p z-1|≤ε := by rw [show -p z-1=-(p z- -1) by ring,abs_neg]; exact a
    rw [← abs_neg,show -(((3+ε^2)*p z-p z^3)/2- -1)=
      ((3+ε^2)*(-p z)-(-p z)^3)/2-1 by ring]
    exact slice_cubic_error he b
  · exact slice_cubic_error he a

/-- Sum the block approximants on the promise, where the outer sign is the sum. -/
theorem slice_sum_upper (hm : 1≤m) (g : Promise (Cube κ)) :
    udeg (blocks fun _ : Fin (2*m-1) => κ) (composition (slice (2*m-1)) fun _ => g) (1/3) ≤
      udeg (ordinary κ) g (1/(6*m)) := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨q,hq,e⟩ := udeg_spec (ordinary κ) g (show 0≤1/(6*(m:ℝ)) by positivity)
  apply udeg_le (p:=fun x => ∑ i,q (x i))
  refine ⟨Deg.sum _ _ fun i _ => ?_,fun x w h => ?_⟩
  · have a := hq.subst (y:=(blocks fun _ : Fin (2*m-1) => κ).coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks fun _ : Fin (2*m-1) => κ).coord) (Sigma.mk i j))
    rwa [mul_one] at a
  unfold composition at h; split at h
  · rename_i c
    rw [← slice_sum h,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin (2*m-1),1/(6*(m:ℝ)) := sum_le_sum fun i _ => e _ _ (c.choose_spec i)
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
        push_cast [Nat.cast_sub (show 1≤2*m by omega)]
        linarith
  · simp at h

#check slice_amplify
#check slice_sum_upper
#print axioms slice_amplify
#print axioms slice_sum_upper
end
end PartialComposition.Unbounded
