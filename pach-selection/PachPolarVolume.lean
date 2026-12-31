module

public import PachPolarLinear

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

def scale (m : ℕ) (r : ℝ) (hr : 0 < r) : Change m where
  toFun x := r • x
  invFun x := r⁻¹ • x
  map_add' := smul_add r
  map_smul' := fun a x => smul_comm r a x
  left_inv := inv_smul_smul₀ hr.ne'
  right_inv := smul_inv_smul₀ hr.ne'

lemma scale_apply {r : ℝ} (hr : 0 < r) (x : V m) : scale m r hr x = r • x := rfl

lemma scale_det {r : ℝ} (hr : 0 < r) : |LinearMap.det (scale m r hr).toLinearMap| = r^m := by
  change |LinearMap.det (r • (LinearMap.id : V m →ₗ[ℝ] V m))| = _
  rw [LinearMap.det_smul,LinearMap.det_id,finrank_euclideanSpace_fin,mul_one,abs_of_pos (by positivity)]

lemma scale_regular {r : ℝ} (hr : 0 < r) : Regular (shape (scale m r hr)) := by
  obtain ⟨_,a,ha,h⟩ := w_regular m
  refine ⟨by simp only [shape,scale_apply,← smul_sum,w_sum,smul_zero],r^2*a,by positivity,?_⟩
  intro i j hij
  have he := h i j hij
  rw [dist_eq_norm] at he
  rw [dist_eq_norm,shape,shape,scale_apply,scale_apply,← smul_sub,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,he]

def dualMap (L : Change m) := ((m:ℝ)+1) • LinearMap.adjoint L.symm.toLinearMap

lemma dualMap_pair (L : Change m) (x y : V m) : ⟪dualMap L x,L y⟫ = ((m:ℝ)+1)*⟪x,y⟫ := by
  rw [dualMap,LinearMap.smul_apply,real_inner_smul_left,LinearMap.adjoint_inner_left,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

def opposite (L : Change m) : Change m := by
  have ker (x : V m) (h : dualMap L x = 0) : x = 0 := by
    have hp := dualMap_pair L x x
    rw [h,inner_zero_left] at hp
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left (by positivity))
  have hin : Function.Injective (dualMap L) := by
    intro x y hxy
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,hxy,sub_self]))
  exact LinearEquiv.ofBijective (dualMap L) ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩

lemma opposite_pair (L : Change m) (x y : V m) : ⟪opposite L x,L y⟫ = ((m:ℝ)+1)*⟪x,y⟫ :=
  dualMap_pair L x y

lemma opposite_scale {r : ℝ} (hr : 0 < r) : opposite (scale m r hr) =
    scale m (((m:ℝ)+1)/r) (by positivity) := by
  apply LinearEquiv.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  have h := opposite_pair (scale m r hr) x y
  rw [scale_apply hr y,real_inner_smul_right] at h
  rw [scale_apply,real_inner_smul_left]
  apply mul_left_cancel₀ hr.ne'
  rw [h,← mul_assoc,mul_div_cancel₀ _ hr.ne']

lemma opposite_det (L : Change m) :
    |LinearMap.det (opposite L).toLinearMap| * |LinearMap.det L.toLinearMap| = ((m:ℝ)+1)^m := by
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  have had : LinearMap.det (LinearMap.adjoint L.symm.toLinearMap) = LinearMap.det L.symm.toLinearMap := by
    rw [← LinearMap.det_toMatrix B.toBasis,← LinearMap.det_toMatrix B.toBasis L.symm.toLinearMap,
      LinearMap.toMatrix_adjoint B B,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.det_transpose]
  have hid : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext x; simp
  rw [← abs_mul,show (opposite L).toLinearMap = dualMap L from rfl,dualMap,LinearMap.det_smul,
    finrank_euclideanSpace_fin,had,mul_assoc,← LinearMap.det_comp,hid,LinearMap.det_id,mul_one,
    abs_of_pos (by positivity)]

/-- In orthonormal coordinates the negative polar is exactly `(m+1)`
times the image under the inverse transpose. -/
theorem opposite_membership (L : Change m) (y : V m) : y ∈ simplex (shape (opposite L)) ↔
    ∀ x ∈ simplex (shape L), -1 ≤ ⟪y,x⟫ := by
  obtain ⟨u,rfl⟩ := (opposite L).surjective y
  have hu : opposite L u ∈ opposite L '' model m ↔ u ∈ model m := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact (opposite L).injective he ▸ hx
    · exact fun h => ⟨u,h,rfl⟩
  rw [shape_image,hu,model,w_membership]
  have hN : 0 < (m:ℝ)+1 := by positivity
  constructor
  · intro h
    rw [simplex_hull]
    apply convexHull_min (t := {x | -1 ≤ ⟪opposite L u,x⟫}) _
      (convex_halfSpace_ge (innerₗ (V m) (opposite L u)).isLinear _)
    rintro _ ⟨i,rfl⟩
    change -1 ≤ ⟪opposite L u,L (w i)⟫
    rw [opposite_pair,real_inner_comm,mul_comm]
    exact (div_le_iff₀ hN).mp (h i)
  · intro h i
    have he := h _ (show L (w i) ∈ simplex (shape L) by
      rw [simplex_hull]; exact subset_convexHull ℝ _ (Set.mem_range_self i))
    rwa [opposite_pair,real_inner_comm,mul_comm,← div_le_iff₀ hN] at he

/-- The fixed-volume polar transfer uses exactly the same determinant
for the primal and the reciprocal determinant for the dual. -/
theorem polar_volume_product (L : Change m) :
    volume.real (simplex (shape L)) * volume.real (simplex (shape (opposite L))) =
      ((m:ℝ)+1)^m * volume.real (model m)^2 := by
  rw [shape_volume,shape_volume,← opposite_det L]; ring

lemma opposite_volume_eq {L M : Change m}
    (h : volume.real (simplex (shape L)) = volume.real (simplex (shape M))) :
    volume.real (simplex (shape (opposite L))) = volume.real (simplex (shape (opposite M))) := by
  apply mul_left_cancel₀ (shape_positive L).ne'
  rw [polar_volume_product,h,polar_volume_product]

end PachSelection.PolarComparison
