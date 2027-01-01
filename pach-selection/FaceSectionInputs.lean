module

public import FaceLogRegular
public import FaceSmallWitness
public import PachLocalRegular

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open GramLift Matrix Finset Orthant Real
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma regular_block_eq (I : Finset (Fin (n+2))) : block I (regular n) = referenceGram (↥I) (s n) := by
  ext i j
  simp only [block,regular,referenceGram,Matrix.of_apply,Subtype.val_inj]
  split <;> ring

lemma unit_energy_gain (I : Finset ι) :
    (Fintype.card (↥I) : ℝ)*(1+s n-Fintype.card (↥I)*s n) -
      (1:↥I → ℝ) ⬝ᵥ block I F.covariance *ᵥ (1:↥I → ℝ) = 2*F.S I := by
  rw [← reference_energy,← regular_block_eq,← dotProduct_sub,← sub_mulVec,S,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,one_mul,Matrix.sub_apply]
  rw [← Finset.sum_coe_sort (s := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort (s := I)]
  refine sum_congr rfl fun j _ => ?_
  simp only [block,Matrix.of_apply,regular,covariance,H]
  split <;> ring

lemma square_displacement (I : Finset ι) :
    (∑ i, ∑ j, (block I F.covariance i j - referenceGram (↥I) (s n) i j)^2) =
      ∑ i ∈ I, ∑ j ∈ I, F.H i j ^ 2 := by
  rw [← regular_block_eq,← Finset.sum_coe_sort (s := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort (s := I)]
  refine sum_congr rfl fun j _ => ?_
  simp only [block,Matrix.of_apply,regular,covariance,H]
  split <;> ring

lemma actual_lower {I : Finset ι} (hl : ∀ v : ι → ℝ,
    (∑ i ∈ I, ∑ j ∈ I, v i*F.signedEntry i j*v j) ≤ 0.002*(∑ i ∈ I, v i^2))
    (x : ↥I → ℝ) : 0.998*(x ⬝ᵥ x) ≤ x ⬝ᵥ block I F.covariance *ᵥ x := by
  let v (i : ι) := if hi : i ∈ I then x ⟨i,hi⟩ else 0
  have hv (i : ↥I) : v i.val = x i := by simp [v,i.property]
  have h := hl v
  have hs (f : ι → ℝ) : (∑ i ∈ I, f i) = ∑ i : ↥I, f i.val := (sum_attach I f).symm
  simp only [hs,hv] at h
  have he : (x ⬝ᵥ block I F.covariance *ᵥ x) +
      (∑ i : ↥I, ∑ j : ↥I, x i * F.signedEntry i.val j.val * x j) = ∑ i, x i^2 := by
    simp only [dotProduct,Matrix.mulVec]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← sum_add_distrib]
    have hd : (∑ j, if i = j then x i^2 else 0) = x i^2 := by simp
    refine Eq.trans ?_ hd
    refine sum_congr rfl fun j _ => ?_
    simp only [block,Matrix.of_apply,covariance,signedEntry,Subtype.val_inj]
    split
    · subst j; ring
    · ring
  simp only [sq] at he h
  change 0.998*(∑ i, x i*x i) ≤ x ⬝ᵥ block I F.covariance *ᵥ x
  linarith only [he,h]

lemma actual_pos {I : Finset ι} (hl : ∀ x : ↥I → ℝ,
    0.998*(x ⬝ᵥ x) ≤ x ⬝ᵥ block I F.covariance *ᵥ x) : (block I F.covariance).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,block,Matrix.of_apply,covariance,F.symm j.val i.val,
      eq_comm (a := j.val) (b := i.val)]
  intro x hx
  rw [star_trivial]
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg (x j))
    (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
  exact (mul_pos (by norm_num : (0:ℝ) < 0.998) hp).trans_le (hl x)

end PachSelection.FacetWeights
