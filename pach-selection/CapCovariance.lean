module

public import CapMoment
public import CapProportion

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

/-- Raw second moments of the normalized lifts of the affine law. -/
def covariance (hk : 63 ≤ k) (i j : ι) :=
  ∫ y, (direction y).val i * (direction y).val j ∂(color hk).μ

lemma cov_integral (hk : 63 ≤ k) (i j : ι) :
    covariance hk i j = (volume.real (source k))⁻¹ * ∫ x in source k, ray x i * ray x j := by
  have hc (l : ι) : Continuous (fun y : E => (direction y).val l) :=
    (show Continuous (fun z : PachPoint (k+1) => z l) by fun_prop).comp
      (continuous_subtype_val.comp continuous_direction)
  change (∫ y, (direction y).val i * (direction y).val j ∂law k) = _
  have hf : Continuous (fun y : E => (direction y).val i * (direction y).val j) :=
    (hc i).mul (hc j)
  rw [law,integral_map affine_measurable.aemeasurable hf.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  exact congrArg (fun t => (volume.real (source k))⁻¹*t)
    (setIntegral_congr_fun (source_measurable k) fun x hx => by
      change (direction (affine x)).val i * (direction (affine x)).val j = ray x i * ray x j
      rw [projected hx])

lemma cov_diagonal (hk : 63 ≤ k) (i : ι) :
    covariance hk i i = mass (source k) i / volume.real (source k) := by
  rw [cov_integral,mass,div_eq_inv_mul]
  simp only [sq]

/-- Exact symmetry statements used for the example. The first
    coordinate is the affine height and the rest are transverse. -/
theorem covariance_bounds (hk : 63 ≤ k) :
    (∀ i j, i ≠ j → covariance hk i j = 0) ∧
    1/((k:ℝ)+1) ≤ covariance hk 0 0 ∧ covariance hk 0 0 ≤ 3/((k:ℝ)+1) ∧
    ∀ i : Fin k, covariance hk i.succ i.succ = (1-covariance hk 0 0)/k ∧
      (1-3/((k:ℝ)+1))/k ≤ covariance hk i.succ i.succ := by
  have hs := source_pos hk
  have hd : 0 < (k:ℝ)+1 := by positivity
  have h₁ : 1/((k:ℝ)+1) ≤ covariance hk 0 0 := by
    rw [cov_diagonal,div_le_div_iff₀ hd hs,one_mul,mul_comm]
    exact conditioned_axis k
  have h₂ : covariance hk 0 0 ≤ 3/((k:ℝ)+1) := by
    rw [cov_diagonal,div_le_div_iff₀ hs hd]
    have hi := mul_le_mul_of_nonneg_left (axial_upper (k:=k)) hd.le
    linarith only [hi,ball_mass (0:ι),source_large hk]
  refine ⟨fun i j hij => ?_,h₁,h₂,?_⟩
  · rw [cov_integral,orthogonal i j hij.symm,mul_zero]
  intro i
  have he (j : Fin k) : mass (source k) j.succ = mass (source k) i.succ := by
    apply equal_mass
    intro U hu
    exact fixes_cap U fun x => by rw [hu,Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero j))
      (Ne.symm (Fin.succ_ne_zero i))]
  have ht := trace (source_finite k)
  rw [Fin.sum_univ_succ] at ht
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have h₃ : covariance hk i.succ i.succ = (1-covariance hk 0 0)/k := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [cov_diagonal,cov_diagonal]
    field_simp
    linarith only [ht]
  exact ⟨h₃,(div_le_div_of_nonneg_right (sub_le_sub_left h₂ _) (Nat.cast_nonneg k)).trans_eq h₃.symm⟩

end PachSelection.LiftBound.Cap
