module

public import PachTransverseDual
public import PachLocalFactor

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory Matrix Real Finset
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

/-- A ray Gram is a precision matrix, in contrast to the covariance
of the halfspace functionals in `probability`. -/
def rayDensity {κ : Type} [Fintype κ] (M : Matrix κ κ ℝ) (x : κ → ℝ) :=
  positiveMask x * exp (-(x ⬝ᵥ (M *ᵥ x))/2)

def rayValue {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :=
  ((√(2*π))⁻¹ ^ Fintype.card κ * √M.det) * ∫ x, rayDensity M x

lemma precision_value (hp : Positive I A) {M : Matrix (↥I) (↥I) ℝ}
    (he : M * block I A = 1) : probability I A = rayValue M := by
  obtain ⟨B,hb,hB⟩ := block_factor hp
  have hm : (block I A)⁻¹ = M := Matrix.inv_eq_left_inv he
  have hd : √M.det = |B.det⁻¹| := by
    rw [← hm,← hB,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Matrix.det_mul,det_transpose,
      ← sq,← inv_pow,sqrt_sq_eq_abs]
  rw [← probability_factor hb hB,integral_factor hb hB (positiveMask_measurable _),rayValue,hd]
  simp only [kernel,hm,rayDensity]

lemma scaled_probability (hp : Positive I A) {r : ι → ℝ} (hr : ∀ i ∈ I, 0 < r i) :
    probability I (fun i j => r i*r j*A i j) = probability I A := by
  obtain ⟨B,hb,hB⟩ := block_factor hp
  let D := diagonal (fun i : ↥I => r i.val)
  have hd : (D*B).det ≠ 0 := by
    rw [det_mul,show D = diagonal (fun i : ↥I => r i.val) from rfl,det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (hr i.val i.property).ne') hb
  have hD : Dᵀ = D := diagonal_transpose _
  have he : D*B*(D*B)ᵀ = block I (fun i j => r i*r j*A i j) := by
    rw [transpose_mul,hD,← Matrix.mul_assoc,Matrix.mul_assoc D B,hB]
    ext i j
    rw [show D = diagonal (fun p : ↥I => r p.val) from rfl,mul_diagonal,diagonal_mul]
    simp only [block,of_apply]
    ring
  rw [← probability_factor hd he,← probability_factor hb hB]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change positiveMask ((D*B) *ᵥ x) = positiveMask (B *ᵥ x)
  rw [← mulVec_mulVec]
  apply prod_congr rfl
  intro i _
  simp only [D,mulVec_diagonal,mul_pos_iff_of_pos_left (hr i.val i.property)]

omit [DecidableEq ι] in
lemma scaled_positive (hp : Positive I A) {r : ι → ℝ} (hr : ∀ i ∈ I, 0 < r i) :
    Positive I (fun i j => r i*r j*A i j) := by
  constructor
  · intro i hi j hj
    change r i*r j*A i j = r j*r i*A j i
    rw [hp.1 i hi j hj,mul_comm (r i) (r j)]
  · intro v hv
    obtain ⟨i,hi,hne⟩ := hv
    refine (hp.2 (fun p => v p*r p) ⟨i,hi,mul_ne_zero hne (hr i hi).ne'⟩).trans_eq ?_
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

end PachSelection.Orthant

namespace PachSelection.FacetSimplex.Parameters.Center
open Orthant
variable {n : ℕ} {T : FacetSimplex n} {P : T.Parameters}
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} (C : P.Center I)

/-- Theorem 12's Gaussian integral, proved for the actual face angle. -/
theorem angle_eq (hc : I.card < n+2) (d : ι → ℝ) (hd : ∀ i ∈ I, 0 < d i) :
    T.internalAngle I = rayValue (C.rayMatrix d) := by
  have hr (i : ι) (hi : i ∈ I) : 0 < rescaled T d i := div_pos (inv_pos.mpr (T.height_pos i)) (hd i hi)
  rw [T.internalAngle_eq,FacetWeights.angle,← scaled_probability (T.gram_positive I hc) hr]
  exact precision_value (scaled_positive (T.gram_positive I hc) hr) (C.inverse_block d hd)

lemma value_pos (hc : I.card < n+2) (d : ι → ℝ) (hd : ∀ i ∈ I, 0 < d i) :
    0 < rayValue (C.rayMatrix d) := by
  rw [← C.angle_eq hc d hd,T.internalAngle_eq,FacetWeights.angle,probability_sqrt (T.gram_positive I hc)]
  exact mask_pos (sqrt_block (T.gram_positive I hc)).1

end PachSelection.FacetSimplex.Parameters.Center
