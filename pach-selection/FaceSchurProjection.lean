module

public import FaceTiltPrecision
public import PachRegularOrthant

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant Orthant.Flux Matrix Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

def design (I : Finset ι) : Matrix (↥I) (Fin (n+1)) ℝ := Matrix.of fun i => T.u i.val

def regression (I : Finset ι) (i : ι) := (block I T.weights.covariance)⁻¹ *ᵥ (T.design I *ᵥ T.u i)

def fitted (I : Finset ι) (x : E) := (T.design I)ᵀ *ᵥ ((block I T.weights.covariance)⁻¹ *ᵥ (T.design I *ᵥ x))

def projected (I : Finset ι) (x : E) := x-T.fitted I x

lemma design_gram (I : Finset ι) : T.design I*(T.design I)ᵀ = block I T.weights.covariance := by
  ext i j
  exact (T.gram i j).symm

lemma projected_orth {I : Finset ι} (hc : I.card < n+2) (x : E) : T.design I *ᵥ T.projected I x = 0 := by
  have hp := block_posDef (T.gram_positive I hc)
  rw [projected,mulVec_sub,fitted,mulVec_mulVec,T.design_gram,mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec,sub_self]

lemma fitted_dot (I : Finset ι) (i : ι) (x : E) : T.fitted I (T.u i) ⬝ᵥ x =
    (T.design I *ᵥ x) ⬝ᵥ T.regression I i := by
  rw [fitted,dotProduct_comm,dotProduct_transpose_mulVec,dotProduct_comm]
  rfl

lemma fitted_self {I : Finset ι} (hc : I.card < n+2) (i : ι) (hi : i ∈ I) :
    T.fitted I (T.u i) = T.u i := by
  have hp := block_posDef (T.gram_positive I hc)
  let k : ↥I := ⟨i,hi⟩
  have he : T.design I *ᵥ T.u i = block I T.weights.covariance *ᵥ Pi.single k 1 := by
    rw [mulVec_single_one]
    exact funext fun j => (T.gram j i).symm
  have hv : (block I T.weights.covariance)⁻¹ *ᵥ
      (block I T.weights.covariance *ᵥ Pi.single k 1) = Pi.single k 1 := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]
  rw [fitted,he,hv,mulVec_single_one]
  rfl

lemma regression_nonpos {I : Finset ι} (hc : I.card < n+2)
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) {i : ι} (hi : i ∉ I) (j : ↥I) :
    T.regression I i j ≤ 0 := by
  have hs (a b : ↥I) (h : a ≠ b) : block I T.weights.covariance a b ≤ 0 := by
    rw [block,of_apply,T.gram]
    exact hn _ _ (fun he => h (Subtype.ext he))
  refine sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
    (precision_nonneg (block_posDef (T.gram_positive I hc)) hs j k) ?_
  exact hn k i (fun e => hi (e ▸ k.property))

lemma projected_dot {I : Finset ι} (hc : I.card < n+2) (i j : ι) :
    T.projected I (T.u i) ⬝ᵥ T.projected I (T.u j) = T.u i ⬝ᵥ T.projected I (T.u j) := by
  change (T.u i-T.fitted I (T.u i)) ⬝ᵥ T.projected I (T.u j) = _
  rw [sub_dotProduct,T.fitted_dot,T.projected_orth hc,zero_dotProduct,sub_zero]

lemma projected_nonpos {I : Finset ι} (hc : I.card < n+2)
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) {i j : ι} (hi : i ∉ I) (hj : j ∉ I) (h : i ≠ j) :
    T.projected I (T.u i) ⬝ᵥ T.projected I (T.u j) ≤ 0 := by
  rw [T.projected_dot hc,projected,dotProduct_sub,dotProduct_comm (T.u i) (T.fitted I (T.u j)),T.fitted_dot]
  exact sub_nonpos.mpr ((hn i j h).trans (sum_nonneg fun k _ => mul_nonneg_of_nonpos_of_nonpos
    (hn k i (fun e => hi (e ▸ k.property))) (T.regression_nonpos hc hn hj k)))

end PachSelection.FacetSimplex
