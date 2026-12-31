module

public import TiltMaximum
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def low (w : I → ℝ) (d : ℝ) : Submodule ℝ (Cube I → ℝ) where
  carrier := {f | HasWeightedDeg w d f}
  zero_mem' := fun _ _ => by simp [walshCoeff,unifAvg]
  add_mem' := by
    intro p q hp hq J h
    change HasWeightedDeg w d p at hp
    change HasWeightedDeg w d q at hq
    have e : walshCoeff (p+q) J = walshCoeff p J + walshCoeff q J := by
      simp only [walshCoeff,Pi.add_apply,add_mul,unifAvg_add]
    rw [e,hp J h,hq J h,add_zero]
  smul_mem' := by
    intro a p hp J h
    change HasWeightedDeg w d p at hp
    have e : walshCoeff (a • p) J = a * walshCoeff p J := by
      simp only [walshCoeff,Pi.smul_apply,smul_eq_mul,mul_assoc,unifAvg_mul_left]
    rw [e,hp J h,mul_zero]

variable {X : Type} [Fintype X]

def openBall (m : X → ℝ) (r : ℝ) := {f : X → ℝ | (∑ x, |f x-m x|) < r}

lemma ball_convex (m : X → ℝ) (r : ℝ) : Convex ℝ (openBall m r) := by
  intro p hp q hq a b ha hb h
  change (∑ x, |p x-m x|) < r at hp
  change (∑ x, |q x-m x|) < r at hq
  have joint : a*(∑ x, |p x-m x|)+b*(∑ x, |q x-m x|) < r := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_add] at h
      rwa [← e,h,zero_mul,one_mul,zero_add]
    linarith only [mul_lt_mul_of_pos_left hp e,mul_le_mul_of_nonneg_left hq.le hb,congrArg (· * r) h]
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib] at joint
  refine lt_of_le_of_lt (sum_le_sum fun x _ => ?_) joint
  change |a*p x+b*q x-m x| ≤ _
  rw [show a*p x+b*q x-m x = a*(p x-m x)+b*(q x-m x) by linarith only [congrArg (· * m x) h]]
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
    abs_add_le (a*(p x-m x)) (b*(q x-m x))

lemma separate (U : Submodule ℝ (X → ℝ)) (m : X → ℝ) {r : ℝ}
    (h : ∀ f ∈ U, r ≤ ∑ x, |f x-m x|) :
    ∃ a : X → ℝ, (∀ f ∈ U, (∑ x, a x*f x) = 0) ∧
      ∀ f ∈ openBall m r, 0 < ∑ x, a x*f x := by
  have dis : Disjoint (openBall m r) (U : Set (X → ℝ)) :=
    Set.disjoint_left.mpr fun f hf hu => (h f hu).not_gt hf
  have op : IsOpen (openBall m r) := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨L,c,left,right⟩ := geometric_hahn_banach_open (ball_convex m r) op U.convex dis
  let a (x : X) := -L (Pi.single x 1)
  have e (f : X → ℝ) : (∑ x, a x*f x) = -L f := by
    have exp : (∑ x, f x • Pi.single x (1:ℝ)) = f := by
      funext j
      simp [Pi.single_apply]
    conv_rhs => rw [← exp]
    simp [a,map_sum,mul_comm,sum_neg_distrib]
  refine ⟨a,fun f hf => ?_,fun f hf => ?_⟩
  · rw [e,neg_eq_zero]
    by_contra ne
    have b := right _ (U.smul_mem ((c-1)/L f) hf)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at b
    linarith
  · have b := right 0 U.zero_mem
    rw [map_zero] at b
    rw [e]
    linarith [left f hf]

end PartialComposition.ProductLaw.Tilt
