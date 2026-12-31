module

public import CapDensity

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "F" => PachPoint (k+1)

def ray (x : F) := ‖x‖⁻¹ • x

lemma ray_norm {x : F} (h : 0 < ‖x‖) : ‖ray x‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp h)

lemma ray_measurable : Measurable (ray (k:=k)) := by unfold ray; fun_prop

lemma ray_coord (x : F) (i : ι) : ‖ray x i‖ ≤ 1 := by
  apply (PiLp.norm_apply_le _ _).trans
  by_cases h : x = 0
  · simp [h,ray]
  · exact (ray_norm (norm_pos_iff.mpr h)).le

lemma ray_integrable {A : Set F} (ha : volume A ≠ ⊤) (i j : ι) :
    IntegrableOn (fun x => ray x i * ray x j) A := by
  have hm (l : ι) : Measurable (fun x : F => ray x l) :=
    (show Continuous (fun y : F => y l) by fun_prop).measurable.comp ray_measurable
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr ha) ((hm i).mul (hm j)).aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ray_coord x j)).trans (ray_coord x i)

/-- A signed coordinate permutation; only the unsigned permutation needs
    to be involutive when computing its inverse in this order. -/
def rotate (p : Equiv.Perm ι) (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1) : F ≃ₗᵢ[ℝ] F where
  toFun x := toLp 2 fun i => s i * x (p i)
  invFun x := toLp 2 fun i => s (p.symm i) * x (p.symm i)
  left_inv x := by ext i; simp [← mul_assoc,← sq,hs]
  right_inv x := by ext i; simp [← mul_assoc,← sq,hs]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring
  norm_map' x := by
    change ‖(toLp 2 (fun i => s i * x (p i)) : F)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,mul_pow,hs,one_mul]
    exact Equiv.sum_comp p (fun j => x j ^ 2)

lemma invariant {A : Set F} (U : F ≃ₗᵢ[ℝ] F) (h : U ⁻¹' A = A) (f : F → ℝ) :
    (∫ x in A, f (U x)) = ∫ x in A, f x := by
  have e := U.measurePreserving.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding f A
  rw [h] at e
  exact e

lemma fixes_cap (U : F ≃ₗᵢ[ℝ] F) (h : ∀ x, U x 0 = x 0) : U ⁻¹' source k = source k := by
  ext x
  simp only [Set.mem_preimage,source,Set.mem_ofPred_eq,U.norm_map,h]

lemma ray_rotate (p : Equiv.Perm ι) (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1) (x : F) (j : ι) :
    ray (rotate p s hs x) j = s j * ray x (p j) := by
  rw [ray,ray,LinearIsometryEquiv.norm_map]
  change ‖x‖⁻¹ * (s j * x (p j)) = s j * (‖x‖⁻¹ * x (p j))
  exact mul_left_comm _ _ _

lemma cross_zero (i j : ι) (hij : i ≠ j) (hi : i ≠ 0) :
    (∫ x in source k, ray x i * ray x j) = 0 := by
  let s := fun l => if l = i then (-1:ℝ) else 1
  have hs (l) : s l ^ 2 = 1 := by unfold s; split <;> norm_num
  let U := rotate (Equiv.refl ι) s hs
  have hU : ∀ x, U x 0 = x 0 := by
    intro x
    change s 0 * x 0 = x 0
    rw [show s 0 = 1 from ite_eq_right (Ne.symm hi),one_mul]
  have he := invariant U (fixes_cap U hU) (fun x => ray x i * ray x j)
  simp only [U,ray_rotate,Equiv.refl_apply,s,ite_true,ite_eq_right (Ne.symm hij),
    one_mul,neg_mul,integral_neg] at he
  linarith only [he]

def mass (A : Set F) (i : ι) := ∫ x in A, ray x i ^ 2

lemma equal_mass {A : Set F} (i j : ι)
    (hA : ∀ U : F ≃ₗᵢ[ℝ] F, (∀ x l, U x l = x (Equiv.swap i j l)) → U ⁻¹' A = A) :
    mass A i = mass A j := by
  let U := rotate (Equiv.swap i j) (fun _ => 1) (by simp)
  have hU : ∀ x l, U x l = x (Equiv.swap i j l) := by intro x l; exact one_mul _
  have h := invariant U (hA U hU) (fun x => ray x i^2)
  simpa only [mass,U,ray_rotate,one_mul,Equiv.swap_apply_left] using h.symm

end PachSelection.LiftBound.Cap
