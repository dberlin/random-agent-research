module

public import FaceStarResidual
public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Finset Real Spherical

variable {ι : Type} [DecidableEq ι] {i j k l : ι} {I : Finset ι} {B : ArrayOn ι}

omit [DecidableEq ι] in
lemma independent_opposite (hd : ∀ r, B r r = 1) (hi : B i l = 0) (hj : B j l = 0) (hk : B k l = 0) :
    opposite B i l j k = -(B j k-B j i*B k i)/√((1-B j i^2)*(1-B k i^2)) := by
  have h₀ : pairDet B i l = 1 := by rw [pairDet,hd,hd,hi]; norm_num
  unfold opposite conditional correction
  simp only [h₀,hi,hj,hk,hd,mul_zero,zero_mul,sub_zero,one_mul,add_zero,div_one,neg_div]
  simp only [← sq]

lemma independent_factor (h : Distinct i j k l) (hI : I = {i,j,k,l}) (hp : Positive I B)
    (hd : ∀ r, B r r = 1) (hi : B i l = 0) (hj : B j l = 0) (hk : B k l = 0) :
    factor I B i l = 2/π*arccos (-(B j k-B j i*B k i)/√((1-B j i^2)*(1-B k i^2))) := by
  have h₀ : pairDet B i l = 1 := by rw [pairDet,hd,hd,hi]; norm_num
  rw [four_pair_factor (plackett _) hp (by simp [hI] : i ∈ I) (by simp [hI] : l ∈ I)
    (by simp [hI] : j ∈ I) (by simp [hI] : k ∈ I) (hI ▸ h.card) h.li.symm h.ij h.ki.symm h.lj h.lk h.kj.symm,
    independent_opposite hd hi hj hk,h₀,Real.sqrt_one,div_one,arccos]
  field_simp

lemma tilt_sqrt {M w : ℝ} (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M) :
    (w-M*w)/√((1-(-M)^2)*(1-(-w)^2)) = w*√((1-M)/((1+M)*(1-w^2))) := by
  have hp := hw.trans hw'
  have h₀ : 0 < 1-M := by linarith only [hm]
  have h₁ : 0 < 1-w^2 := by nlinarith only [pow_le_pow_left₀ hw (hw'.trans hm) 2]
  have h₂ : 0 < 1+M := by positivity
  rw [neg_sq,neg_sq,show 1-M^2 = (1-M)*(1+M) by ring,mul_assoc,
    Real.sqrt_mul h₀.le,Real.sqrt_div h₀.le]
  field_simp
  linarith only [congrArg (w * ·) (Real.sq_sqrt h₀.le)]

lemma independent_coeffs (h : Distinct i j k l) (hI : I = {i,j,k,l}) (hp : Positive I B)
    (hd : ∀ r, B r r = 1) (hs : ∀ r s, B r s = B s r)
    (hi : B i l = 0) (hj : B j l = 0) (hk : B k l = 0)
    {M w : ℝ} (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M)
    (hij : B i j = -M) (hik : B i k = -w) (hjk : B j k = w) :
    factor I B i l = 2/π*(model M w).a ∧ factor I B j l = 2/π*(model M w).b ∧
    factor I B k l = 2/π*(model M w).c := by
  have h' : Distinct j i k l := ⟨h.ij.symm,h.kj,h.ki,h.lj,h.li,h.lk⟩
  have h'' : Distinct k i j l := ⟨h.ki,h.kj.symm,h.ij.symm,h.lk,h.li,h.lj⟩
  have ht := tilt_sqrt hm hw hw'
  have he : 0 ≤ 1-w^2 := by nlinarith only [pow_le_pow_left₀ hw (hw'.trans hm) 2]
  refine ⟨?_,?_,?_⟩
  · rw [independent_factor h hI hp hd hi hj hk,hjk,hs j i,hij,hs k i,hik,neg_mul_neg,neg_div,ht]
    rfl
  · rw [independent_factor h' (by rw [hI]; ext; simp; tauto) hp hd hj hi hk,hik,hij,hs k j,hjk,
      show -(-w- -M*w) = w-M*w by ring]
    rw [neg_sq w] at ht
    rw [ht]; rfl
  rw [independent_factor h'' (by rw [hI]; ext; simp; tauto) hp hd hk hi hj,hij,hik,hjk,neg_sq,
    show -(-M- -w*w) = M-w^2 by ring,← sq,Real.sqrt_sq he]
  rfl

end PachSelection.Orthant.Star
