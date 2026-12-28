module

public import ApexSectionSlice

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile
open scoped RealInnerProductSpace Classical

variable {m : ℕ}

def axis (m : ℕ) : V (m+1) := WithLp.toLp 2 fun _ => 1/heightNorm m

theorem axis_norm (m : ℕ) : ‖axis m‖ = 1 := by
  have h : ‖axis m‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [axis,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,Finset.sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,div_pow,one_pow,
      show heightNorm m ^ 2 = (m:ℝ)+1 from sq_sqrt (by positivity)]
    field_simp
  nlinarith [norm_nonneg (axis m)]

theorem axis_center (m : ℕ) (Y : ℝ) : center m Y = (1-exp Y) • axis m := by
  ext i
  change (1-exp Y)/heightNorm m = (1-exp Y)*(1/heightNorm m)
  ring

theorem axis_inner (x : V (m+1)) : ⟪axis m,x⟫ = (∑ i, x i)/heightNorm m := by
  simp [axis,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,div_eq_mul_inv,Finset.sum_mul,mul_comm]

theorem axis_edge (m : ℕ) (X Y : ℝ) (u : Chart (m+1)) :
    ⟪axis m,edgeMap (edgeMatrix m X Y) u⟫ = exp Y * ∑ i, u i := by
  rw [axis_inner]
  have e (i) : edgeMap (edgeMatrix m X Y) u i = side m X Y * u i +
      ((heightNorm m * exp Y-side m X Y)/((m:ℝ)+1)) * ∑ j, u j := axial_action _ _ _ _
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  have p : 0 < heightNorm m := by unfold heightNorm; positivity
  field_simp
  ring

def reference (m : ℕ) (X Y : ℝ) : Pyramid m where
  p := center m Y
  z := axis m
  M := edgeMatrix m X Y
  H := exp Y
  hz := axis_norm m
  hH := exp_pos _
  hp := by rw [axis_center,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm]; ring
  he := axis_edge m X Y

theorem reference_vertex (X Y : ℝ) (i : Fin (m+1)) :
    embed (reference m X Y).e ((reference m X Y).vertex i) = dilation m X Y • vertex i := by
  rw [Pyramid.vertex_eq]
  change place X Y (unit i) - axis m = _
  ext j
  change place X Y (unit i) j - 1/heightNorm m = dilation m X Y *
    (scale m * ((if i = j then 1 else 0) - 1/((m:ℝ)+1)))
  rw [place_apply,unit_sum,unit,side]
  simp only [eq_comm (a := j) (b := i)]
  ring

theorem reference_face (X Y t : ℝ) (i : Fin (m+1)) :
    embed (reference m X Y).e ((reference m X Y).face t i) = (t*dilation m X Y) • vertex i := by
  have h : embed (reference m X Y).e (reference m X Y).foot = 0 := by
    rw [Pyramid.foot_eq]
    exact sub_eq_zero.mpr (axis_center _ _)
  rw [Pyramid.face,shifted,embed_add,embed_smul,embed_smul,h,smul_zero,zero_add,reference_vertex,
    smul_smul]

/-- Equal edges and centroid at the origin. Full dimension is imposed by the
positive volume condition in the comparison statement. -/
def Regular (v : Fin (m+1) → V m) : Prop :=
  (∑ i, v i) = 0 ∧ ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → dist (v i) (v j) ^ 2 = d

theorem regular (m : ℕ) (X Y : ℝ) {t : ℝ} (ht : 0 < t) : Regular ((reference m X Y).face t) := by
  let P := reference m X Y
  have h (i) : embed P.e (P.face t i) = (t*dilation m X Y) • vertex i := reference_face X Y t i
  constructor
  · apply embed_injective P.e
    rw [embed_sum,embed_zero]
    change (∑ i, embed P.e (P.face t i)) = 0
    simp only [h,← Finset.smul_sum]
    have e : ∑ i : Fin (m+1), vertex i = 0 := by
      let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toLinearEquiv
      apply L.injective
      rw [map_sum,map_zero]
      ext j
      rw [Finset.sum_apply]
      change (∑ i, scale m * ((if i = j then 1 else 0) - 1/((m:ℝ)+1))) = 0
      simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',mem_univ,ite_true,
        Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      field_simp
      ring
    rw [e,smul_zero]
  · have p : 0 < dilation m X Y := exp_pos _
    refine ⟨(t*dilation m X Y)^2 * (2*((m:ℝ)+1)/((m:ℝ)+2)),by positivity,?_⟩
    intro i j ne
    have a : ‖vertex i - vertex j‖ ^ 2 = 2*((m:ℝ)+1)/((m:ℝ)+2) := by
      rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
        vertex_gram,vertex_gram,vertex_gram]
      simp only [ne,ite_false,ite_true]
      ring
    change dist (P.face t i) (P.face t j) ^ 2 = _
    rw [dist_eq_norm,← embed_norm P.e]
    have sub (x y) : embed P.e (x-y) = embed P.e x - embed P.e y := by simp [embed]
    rw [sub,h,h,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,a]

#check regular
#print axioms regular

end PachSelection.ApexSection
