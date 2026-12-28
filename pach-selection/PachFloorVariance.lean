module

public import PachFloorCube
public import PachCoordinates

@[expose] public section
noncomputable section
namespace PachSelection.FloorCube
open MeasureTheory Metric Real Finset
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {R : ℝ}
local notation "E" => EuclideanSpace ℝ ι

private theorem pair_mean (hR : 0 < R) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1) (i j : ι) :
    (∫ x, ⟪x i • v i,x j • v j⟫ ∂law ι R) = if i=j then R^2/3 else 0 := by
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,integral_mul_const]
  by_cases h : i = j
  · subst j
    simp only [← sq,second hR,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,ite_true]
  · rw [cross hR (Ne.symm h),zero_mul,ite_eq_right h]

private theorem square_mean (hR : 0 < R) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1) :
    (∫ x, ‖∑ i, x i • v i‖^2 ∂law ι R) = (Fintype.card ι:ℝ) * R^2/3 := by
  have hi (i j) : Integrable (fun x => ⟪x i • v i,x j • v j⟫) (law ι R) :=
    continuous_integrable hR (by fun_prop)
  simp_rw [← real_inner_self_eq_norm_sq,sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [integral_finsetSum _ (fun j _ => hi _ j),pair_mean hR v hv,
    Finset.sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  ring

private theorem mixed_mean (hR : 0 < R) (v : ι → E) (w : E) :
    (∫ x, ⟪w,∑ i, x i • v i⟫ ∂law ι R) = 0 := by
  simp_rw [inner_sum,real_inner_smul_right]
  rw [integral_finsetSum _ (fun i _ => continuous_integrable hR (by fun_prop))]
  simp only [integral_mul_const,mean hR,zero_mul,sum_const_zero]

theorem shifted_mean (hR : 0 < R) (v : ι → E) (hv : ∀ i, ‖v i‖ = 1) (w : E) :
    (∫ x, 1+‖w + ∑ i, x i • v i‖^2 ∂law ι R) = 1 + ‖w‖^2 + (Fintype.card ι:ℝ) * R^2/3 := by
  let : IsProbabilityMeasure (law ι R) := probability _ hR
  let f := fun x : ι → ℝ => ∑ i, x i • v i
  have hf : Continuous f := by unfold f; fun_prop
  have hm := continuous_integrable hR (show Continuous (fun x => ⟪w,f x⟫) by fun_prop)
  have hq : Integrable (fun x => ‖f x‖^2) (law ι R) := continuous_integrable hR (by fun_prop)
  change (∫ x, 1+‖w+f x‖^2 ∂law ι R) = _
  simp_rw [norm_add_sq_real]
  rw [integral_add (integrable_const _) (continuous_integrable hR (by fun_prop)),
    integral_add (continuous_integrable hR (by fun_prop)) hq,
    integral_add (integrable_const _) (hm.const_mul _),integral_const_mul]
  simp only [f,mixed_mean hR,square_mean hR v hv,integral_const,probReal_univ,one_smul]
  ring

def energy (B : E →ₗ[ℝ] E) (w : E) (x : ι → ℝ) : ℝ := 1 + ‖B (w + WithLp.toLp 2 x)‖ ^ 2

theorem energy_cont (B : E →ₗ[ℝ] E) (w : E) : Continuous (energy B w) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous
  have b := B.continuous_of_finiteDimensional
  unfold energy
  fun_prop

theorem energy_mean (B : E →ₗ[ℝ] E) (hR : 0 < R)
    (hunit : ∀ i, ‖B (EuclideanSpace.basisFun ι ℝ i)‖ = 1) (w : E) :
    (∫ x, energy B w x ∂law ι R) = 1+‖B w‖^2 + (Fintype.card ι:ℝ)*R^2/3 := by
  let v := fun i => B (EuclideanSpace.basisFun ι ℝ i)
  have e (x : ι → ℝ) : WithLp.toLp 2 x = ∑ i, x i • EuclideanSpace.basisFun ι ℝ i := by
    simpa only [EuclideanSpace.basisFun_repr,WithLp.ofLp_toLp] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 x)).symm
  have a (x) : energy B w x = 1 + ‖B w + ∑ i, x i • v i‖ ^ 2 := by
    rw [energy,e,map_add,map_sum]
    simp only [v,map_smul]
  simp_rw [a]
  exact shifted_mean hR v hunit _

end PachSelection.FloorCube

namespace PachSelection.RowCoordinates
open MeasureTheory
variable {ι : Type*} [Fintype ι] {r : ι → EuclideanSpace ℝ (Option ι)} (C : RowCoordinates r)

theorem unit_images (hr : ∀ i, ‖r i‖ = 1) (i : ι) : ‖C.B (EuclideanSpace.basisFun ι ℝ i)‖ = 1 := by
  classical
  rw [C.norm_B,EuclideanSpace.basisFun_apply,Finset.sum_eq_single i]
  · simpa using hr i
  · intro j _ h; simp [h]
  · simp

end PachSelection.RowCoordinates

#check PachSelection.RowCoordinates.unit_images
#print axioms PachSelection.RowCoordinates.unit_images
#check PachSelection.FloorCube.energy_mean
#print axioms PachSelection.FloorCube.energy_mean
