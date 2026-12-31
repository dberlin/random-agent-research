module

public import TiltExpansion

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical
variable {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]

def inflate (f : Cube {i // p i} → ℝ) (x : Cube I) := f (fun i => x i.val)

private lemma mean_product {J K : Type} [Fintype J] [Fintype K]
    (e : Cube I ≃ Cube J × Cube K) (f : Cube J → ℝ) (g : Cube K → ℝ) :
    unifAvg (fun x => f (e x).1 * g (e x).2) = unifAvg f * unifAvg g := by
  have h := Equiv.sum_comp e (fun y => f y.1 * g y.2)
  change (∑ x, f (e x).1 * g (e x).2) = _ at h
  unfold unifAvg
  rw [h,Fintype.sum_prod_type,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,mul_inv]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,smul_eq_mul]
  ring

lemma split_mean (f : Cube {i // p i} → ℝ) (g : Cube {i // ¬p i} → ℝ) :
    unifAvg (fun x : Cube I => inflate p f x * inflate (fun i => ¬p i) g x) =
      unifAvg f * unifAvg g :=
  mean_product (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)) f g

lemma split_value (b : I → ℝ) (f : Cube {i // p i} → ℝ) :
    value b (inflate p f) = value (fun i => b i.val) f * ∏ j : {i // ¬p i}, b j.val := by
  let u (i : I) (x : Bool) := (1+b i*sgn x)*sgn x
  let h (x : Cube {i // p i}) := (∏ i, u i.val (x i))*f x
  let k (x : Cube {i // ¬p i}) := ∏ i, u i.val (x i)
  have e : unifAvg k = ∏ j : {i // ¬p i}, b j.val := by
    rw [show k = _ from (rfl : k = fun x => ∏ i, u i.val (x i)),
      unifAvg_prod_factor_real (fun (i : {i // ¬p i}) x => u i.val x)]
    exact prod_congr rfl fun _ _ => by simp [u,sgn]; ring
  have v : unifAvg h = value (fun i => b i.val) f := by
    simp only [value,prodDensity,walsh,← prod_mul_distrib,h,u,bit]
  rw [← e,← v,← split_mean]
  unfold value
  congr 1
  funext x
  rw [prodDensity,walsh,← prod_mul_distrib,← Fintype.prod_subtype_mul_prod_subtype p]
  exact mul_right_comm _ _ _

lemma lift_degree {w : I → ℝ} {D : ℝ} {g : Cube {i // p i} → ℝ}
    (d : HasWeightedDeg (fun i => w i.val) D g) : HasWeightedDeg w D (inflate p g) := by
  let e : {i // p i} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have ex (x : Cube I) : inflate p g x =
      ∑ J, walshCoeff g J * walsh (J.map e) x := by
    rw [inflate,walsh_expansion g]
    refine sum_congr rfl fun J _ => ?_
    rw [walsh,walsh,prod_map]
    rfl
  intro K hk
  unfold walshCoeff
  simp_rw [ex,sum_mul,mul_assoc,unifAvg_sum,unifAvg_mul_left,walsh_orthog]
  apply sum_eq_zero
  intro J _
  by_cases eq : J.map e = K
  · subst K
    rw [sum_map] at hk
    rw [d J hk,zero_mul]
  · rw [ite_eq_right eq,mul_zero]

end PartialComposition.ProductLaw.Tilt
