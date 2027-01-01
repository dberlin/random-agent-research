module

public import FaceLinearMass
public import FaceBoostAngle

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Real Clipped GramLift GramLift.Layer
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def sizeOn (I : Finset ι) (i : ι) := √(∑ j ∈ I, F.signedEntry i j^2)

def charge (I : Finset ι) (i : ι) := 1.004*(F.sizeOn I i)^2-0.10*(F.sizeOn I i)^3

def penalty (I : Finset ι) := 0.502*squares F I - 0.10*(∑ i ∈ I, F.sizeOn I i^3)

lemma size_sq (I : Finset ι) (i : ι) : F.sizeOn I i^2 = ∑ j ∈ I, F.signedEntry i j^2 :=
  Real.sq_sqrt (by positivity)

lemma charge_nn {I : Finset ι} {i : ι} (hs : F.sizeOn I i ≤ 1) : 0 ≤ F.charge I i := by
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (F.sizeOn I i)),sq_nonneg (F.sizeOn I i)]

lemma charge_le (hq : 2 ≤ q) (hm : F.LightMass q) (hn : ∀ i j, 0 ≤ F.signedEntry i j)
    (I : Finset ι) (i : ι) : F.charge I i ≤ 0.000000001*GramLift.Layer.row F.signedEntry I i := by
  have hh : F.sizeOn I i^2 ≤ 0.0000000001*GramLift.Layer.row F.signedEntry I i := by
    rw [size_sq,GramLift.Layer.row,mul_sum]
    exact sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (F.entry_of_mass hq hm i j) (hn i j)
  have hr : 0 ≤ GramLift.Layer.row F.signedEntry I i := sum_nonneg fun j _ => hn i j
  unfold charge
  linarith only [hh,hr,pow_nonneg (show 0 ≤ F.sizeOn I i from sqrt_nonneg _) 3]

lemma strip_penalty {R I : Finset ι} (hr : R ⊆ I) :
    F.penalty I ≤ 0.502*squares F R + ∑ i ∈ I \ R, F.charge I i := by
  have hh : (∑ i ∈ R, ∑ j ∈ I \ R, F.signedEntry i j^2) ≤ ∑ j ∈ I \ R, F.sizeOn I j^2 := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [size_sq,sum_congr rfl (fun i (_ : i ∈ R) => congrArg (fun x : ℝ => x^2) (F.signed_symm i j))]
    exact sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => sq_nonneg _)
  have he : squares F I = (∑ i ∈ I \ R, F.sizeOn I i^2)+
      (∑ i ∈ R, ∑ j ∈ I \ R, F.signedEntry i j^2)+squares F R := by
    simp only [squares,size_sq]
    rw [← sum_sdiff hr,add_assoc,← sum_add_distrib (s := R)]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => (sum_sdiff hr).symm)
  have hc : (∑ i ∈ I \ R, F.sizeOn I i^3) ≤ ∑ i ∈ I, F.sizeOn I i^3 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => pow_nonneg (sqrt_nonneg _) 3)
  simp only [penalty,charge,sum_sub_distrib,← mul_sum]
  linarith only [he,hh,hc]

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open FacetWeights Real Finset
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma nonnegative_signed (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) (i j : ι) :
    0 ≤ T.weights.signedEntry i j := by
  unfold signedEntry
  split
  · exact le_rfl
  next h => exact neg_nonneg.mpr ((T.dihedral_nonobtuse i j).mp (hd i j h))

lemma unit_rows (hqn : q ≤ n) (hn : ∀ i j, 0 ≤ T.weights.signedEntry i j)
    {I : Finset ι} (hi : I.card ≤ q) (i : ι) (h : i ∈ I) : T.weights.sizeOn I i ≤ 1 := by
  have hl : T.weights.LowerRestricted q 1 := by
    intro K hk v
    have hu := T.weights.signed_upper (T.gram_positive K (by omega)) (fun j => |v j|)
    simp only [sq_abs] at hu
    have he : |∑ j ∈ K, ∑ l ∈ K, v j*T.weights.signedEntry j l*v l| ≤ ∑ j ∈ K, v j^2 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_)
      simpa only [abs_mul,abs_of_nonneg (hn _ _)] using hu
    rw [neg_mul,one_mul]; exact (abs_le.mp he).1
  have hs := T.weights.squared_row_of_lower zero_le_one hl hi (T.gram_positive I (by omega)) h
  exact le_of_sq_le_sq (by rw [size_sq,one_pow]; exact hs) zero_le_one

end PachSelection.FacetSimplex
