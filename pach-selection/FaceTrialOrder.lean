module

public import FaceNonnegativeSpectrum
public import FaceSignedRatio

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Real Finset
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A E S : Matrix ι ι ℝ}

lemma unit_det_add (he : E.PosSemidef) : 1 ≤ (1+E).det := by
  have hh := (Matrix.PosDef.one.add_posSemidef he).isHermitian
  have ht (v : ι → ℝ) : 1*(v ⬝ᵥ v) ≤ v ⬝ᵥ (1+E) *ᵥ v := by
    rw [one_mul,add_mulVec,one_mulVec,dotProduct_add]
    exact le_add_of_nonneg_right (by simpa only [star_trivial] using he.dotProduct_mulVec_nonneg v)
  rw [show (1+E).det = ∏ i, hh.eigenvalues i from hh.det_eq_prod_eigenvalues]
  simpa only [prod_const_one] using prod_le_prod₀ (s := univ) (f := fun _ : ι => (1:ℝ))
    (g := hh.eigenvalues) (fun _ _ => zero_le_one) (fun i _ => spectral_lower hh ht i)

lemma det_add_psd (ha : A.PosDef) (he : E.PosSemidef) : A.det ≤ (A+E).det := by
  let C := CFC.sqrt A
  have hc : C*C = A := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg
  have hu : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hn := ha.det_pos
    rw [← hc,det_mul,hz,zero_mul] at hn
    exact hn.false
  have hs : Cᴴ = C := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hh : C*(C⁻¹)ᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose (Matrix.nonsing_inv_mul C hu)
    rwa [conjTranspose_mul,hs,conjTranspose_one] at h
  have hk : C*(1+(C⁻¹)ᴴ*E*C⁻¹)*C = A+E := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,hc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hh,Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul C hu,Matrix.mul_one]
  have hd := unit_det_add (he.conjTranspose_mul_mul_same C⁻¹)
  rw [← hk,det_mul,det_mul]
  refine le_trans (le_mul_of_one_le_right ha.det_pos.le hd) ?_
  rw [← hc,det_mul]
  exact le_of_eq (by ring)

lemma trial_det_order (hs : S.PosSemidef) {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) :
    log (1+S).det ≤ log (diagonal (fun i => t i^2)+S).det := by
  have he : (diagonal (fun i => t i^2-1)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (one_le_pow₀ (ht i)))
  have hd : diagonal (fun i => t i^2-1) = diagonal (fun i => t i^2)-1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd] at he
  have ha := Matrix.PosDef.one.add_posSemidef hs
  have hh := det_add_psd ha he
  rw [show 1+S+(diagonal (fun i => t i^2)-1) = diagonal (fun i => t i^2)+S by abel] at hh
  exact Real.log_le_log ha.det_pos hh

end PachSelection.GramLift
