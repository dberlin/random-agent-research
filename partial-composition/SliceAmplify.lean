module
public import SliceGap
public import PromiseBoost
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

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
  exact promise_boost (ordinary κ) g (by positivity) he esq.le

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
