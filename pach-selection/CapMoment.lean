module

public import CapDiagonal

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset WithLp
open scoped RealInnerProductSpace
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

private lemma expand (u x : F) : ⟪u,ray x⟫^2 =
    ∑ i, ∑ j, (u i*u j)*(ray x i*ray x j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply,star_trivial]
  ring

lemma diagonal_sum (u : F) : (∫ x in source k, ⟪u,ray x⟫^2) = ∑ i, u i ^ 2 * mass (source k) i := by
  have hi (i j : ι) : IntegrableOn (fun x => (u i * u j)*(ray x i*ray x j)) (source k) :=
    (ray_integrable (source_finite k) i j).const_mul _
  simp_rw [expand]
  rw [integral_finsetSum univ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (fun j _ => hi i j)]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [integral_const_mul,mass,sq]
    simp only [sq]
  · intro j _ hj
    rw [integral_const_mul,orthogonal i j hj,mul_zero]

lemma projected {x : F} (hx : x ∈ source k) : (direction (affine x)).val = ray x := by
  unfold ray
  exact (inv_smul_eq_iff₀ hx.1.ne').mpr (affine_dir hx).symm |>.symm

lemma unit_sum (u : F) (hu : ‖u‖ = 1) : ∑ i, u i ^ 2 = 1 := by
  have hsq : ‖u‖^2 = 1 := by rw [hu,one_pow]
  simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using hsq

/-- The exact cap law has directional second moments bounded uniformly
    away from the empirical target, without a spectral assumption. -/
theorem moment (hk : 63 ≤ k) (u : F) (hu : ‖u‖ = 1) :
    1 / (5/2*((k:ℝ)+1)) ≤ ∫ y, ⟪u,(direction y).val⟫^2 ∂(color hk).μ := by
  have hm : Continuous (fun y : E => ⟪u,(direction y).val⟫^2) :=
    (continuous_const.inner (continuous_subtype_val.comp continuous_direction)).pow _
  change _ ≤ ∫ y, _ ∂(law k)
  rw [law,integral_map affine_measurable.aemeasurable hm.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← Measure.real]
  have he : (∫ x in source k, ⟪u,(direction (affine x)).val⟫^2) =
      ∫ x in source k, ⟪u,ray x⟫^2 := by
    refine setIntegral_congr_fun (source_measurable k) fun x hx => ?_
    rw [projected hx]
  rw [he,diagonal_sum,le_inv_mul_iff₀ (source_pos hk),mul_one_div]
  calc
    _ = ∑ i, u i^2 * (volume.real (source k)/(5/2*((k:ℝ)+1))) := by rw [← sum_mul,unit_sum u hu,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (diagonal hk i) (sq_nonneg _)

end PachSelection.LiftBound.Cap
