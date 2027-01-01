module

public import FaceShiftComparison
public import FaceTiltMass
public import FaceTiltCDF

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory Finset Real Spherical ChiThree
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℝ}

lemma shifted_quad (ha : A.PosDef) (v x : κ → ℝ) :
    quad A⁻¹ (x+A *ᵥ v) = quad A⁻¹ x+2*((x+A *ᵥ v) ⬝ᵥ v)-quad A v := by
  have he : A⁻¹ *ᵥ A *ᵥ v = v := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),one_mulVec]
  have hs := dotProduct_transpose_mulVec A⁻¹ x (A *ᵥ v)
  rw [symmetry ha.inv,he] at hs
  simp only [quad,mulVec_add,he,add_dotProduct,dotProduct_add]
  rw [← hs,dotProduct_comm (A *ᵥ v) v]
  ring

lemma exponential_tilt (ha : A.PosDef) (v : κ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    exp (-quad A v/2)*test true (bell A⁻¹) ≤ shifted (A *ᵥ v) (bell A⁻¹) := by
  let m := A *ᵥ v
  let f := fun x => mask true x*bell A⁻¹ x
  change exp _ * (∫ x, f x) ≤ _
  rw [← integral_add_right_eq_self f m,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x => ?_)
    (shift_int m (bell_integrable ha.inv)) (.of_forall fun x => ?_)
  · refine mul_nonneg (exp_pos _).le (mul_nonneg ?_ (exp_pos _).le)
    exact prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  change exp (-quad A v/2)*(mask true (x+m)*bell A⁻¹ (x+m)) ≤ mask true (x+m)*bell A⁻¹ x
  rcases mask_cases (x+m) with h|⟨hx,h⟩
  · simp [h]
  have hp : 0 ≤ (x+m) ⬝ᵥ v := sum_nonneg fun i _ => mul_nonneg (hx i) (hv i)
  rw [h,one_mul,one_mul,bell,bell,← exp_add,exp_le_exp]
  unfold m at hp ⊢
  rw [shifted_quad ha]
  linarith only [hp]

end PachSelection.Orthant.Flux

namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory Finset Real Spherical ChiThree
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma independent_shift (hd : ∀ i ∈ I, A i i = 1) (m : ↥I → ℝ) :
    shiftedProbability I (Orthant.diag A) m = ∏ i, success (m i) := by
  have hB : block I (Orthant.diag A) = 1 := by
    ext i j
    simp only [block,of_apply,Orthant.diag,hd i.val i.property,Matrix.one_apply,Subtype.val_inj]
  let g (i : ↥I) (t : ℝ) := if 0 < t+m i then (1:ℝ) else 0
  have he (i : ↥I) : (∫ t, g i t ∂standard) = success (m i) := by
    rw [success,← integral_indicator_one measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun t => by
      have h : 0 < t+m i ↔ -m i < t := by constructor <;> intro hh <;> linarith only [hh]
      simp only [g,Set.indicator,Set.mem_Ioi,Pi.one_apply,h])
  have hh : (∫ x, mask true (x+m) ∂iid (↥I)) = ∏ i, success (m i) := by
    change (∫ x, ∏ i, g i (x i) ∂Measure.pi (fun _ => standard)) = _
    rw [integral_fintype_prod_eq_prod g]
    exact prod_congr rfl fun i _ => he i
  rw [← hh,integral_iid,shiftedProbability,mass (block_posDef (unit_diag_positive hd)),hB]
  simp only [shifted,kernel,hB,inv_one,one_mulVec,det_one,sqrt_one,mul_one,Fintype.card_coe,
    inv_pow,div_eq_mul_inv]
  rw [mul_comm]

lemma tilt_to_product (ha : Positive I A) (hd : ∀ i ∈ I, A i i = 1)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) (v : ↥I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    probability I A ≤ exp (quad (block I A) v/2)*(∏ i, success ((block I A *ᵥ v) i)) := by
  let m := block I A *ᵥ v
  have h₁ := shifted_mono ha (unit_diag_positive hd) (by simp [Orthant.diag]) (by
    intro i hi j hj
    rw [Orthant.diag]
    split
    next e => subst j; exact le_rfl
    next e => exact hn i hi j hj e) m
  rw [independent_shift hd] at h₁
  have hh : exp (-quad (block I A) v/2)*probability I A ≤ shiftedProbability I A m := by
    rw [probability_eq,← mul_div_assoc,shiftedProbability]
    exact div_le_div_of_nonneg_right (exponential_tilt (block_posDef ha) v hv) (mass_pos (block_posDef ha)).le
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)

end PachSelection.Orthant.Flux
