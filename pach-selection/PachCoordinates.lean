module

public import Mathlib

/-! Projective coordinates of a replacement row, with `none` the replaced position. -/

@[expose] public section

namespace PachSelection

open Module Matrix Submodule
open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ (Option ι)

/-- All choices are made from the other rows, before choosing any replacement. -/
structure RowCoordinates (r : ι → V) where
  independent : LinearIndependent ℝ r
  basis : OrthonormalBasis ι ℝ (span ℝ (Set.range r))
  normal : V
  norm_normal : ‖normal‖ = 1
  normal_span : ℝ ∙ normal = (span ℝ (Set.range r))ᗮ

namespace RowCoordinates

variable {r : ι → EuclideanSpace ℝ (Option ι)}

def ofIndependent (hr : LinearIndependent ℝ r) : RowCoordinates r := by
  let S := span ℝ (Set.range r)
  have hdim : finrank ℝ S = Fintype.card ι := finrank_span_eq_card hr
  have hone : finrank ℝ Sᗮ = 1 := by
    have h := S.finrank_add_finrank_orthogonal
    rw [hdim, finrank_euclideanSpace, Fintype.card_option] at h
    exact Nat.add_left_cancel h
  let b := stdOrthonormalBasis ℝ Sᗮ
  let i : Fin (finrank ℝ Sᗮ) := ⟨0, by omega⟩
  have hn : ‖(b i : V)‖ = 1 := b.orthonormal.1 i
  refine ⟨hr, (stdOrthonormalBasis ℝ S).reindex (Fintype.equivFinOfCardEq hdim.symm).symm,
    b i, hn, eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem ..).mpr (b i).property) ?_⟩
  have hne : (b i : V) ≠ 0 := by intro h; simp [h] at hn
  exact (finrank_span_singleton hne).trans hone.symm

variable (C : RowCoordinates r)

/-- The actual row combination, with values in the span. -/
def rows : E ≃ₗ[ℝ] span ℝ (Set.range r) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans (Basis.span C.independent).equivFun.symm

theorem rows_apply (z : E) : (C.rows z : V) = ∑ i, z i • r i := by
  change ((Basis.span C.independent).equivFun.symm z.ofLp : V) = _
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul, Basis.coe_span_apply]

/-- The square row map used for the Jacobian. -/
def B : E →ₗ[ℝ] E := C.basis.repr.toLinearEquiv.toLinearMap.comp C.rows.toLinearMap

theorem inj : Function.Injective C.B := C.basis.repr.injective.comp C.rows.injective

theorem norm_B (z : E) : ‖C.B z‖ = ‖∑ i, z i • r i‖ := by
  rw [← C.rows_apply]
  exact C.basis.repr.norm_map _

def t (x : V) : ℝ := ⟪x, C.normal⟫_ℝ

theorem t_eq_zero_iff (x : V) : C.t x = 0 ↔ x ∈ span ℝ (Set.range r) := by
  rw [t, ← mem_orthogonal_singleton_iff_inner_left, C.normal_span, orthogonal_orthogonal]

theorem t_normal : C.t C.normal = 1 := by
  rw [t, real_inner_self_eq_norm_sq, C.norm_normal, one_pow]

theorem t_row (i : ι) : C.t (r i) = 0 :=
  (C.t_eq_zero_iff _).mpr (subset_span (Set.mem_range_self i))

def a (x : V) : E := C.rows.symm ⟨x - C.t x • C.normal, by
  apply (C.t_eq_zero_iff _).mp
  rw [t, inner_sub_left, real_inner_smul_left]
  change C.t x - C.t x * C.t C.normal = 0
  rw [C.t_normal, mul_one, sub_self]⟩

theorem decompose (x : V) : (C.rows (C.a x) : V) + C.t x • C.normal = x := by
  rw [a, LinearEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

def w (x : V) : E := (C.t x)⁻¹ • C.a x

def sgn (x : V) : Bool := decide (0 < C.t x)

def height (x : V) : ℝ := Real.sqrt (1 + ‖C.B (C.w x)‖ ^ 2)

theorem height_pos (x : V) : 0 < C.height x := by unfold height; positivity

theorem project (x : V) (hx : x ∉ span ℝ (Set.range r)) :
    (C.rows (C.w x) : V) + C.normal = (C.t x)⁻¹ • x := by
  have ht := mt (C.t_eq_zero_iff x).mp hx
  rw [w, map_smul, Submodule.coe_smul]
  conv_rhs => arg 2; rw [← C.decompose x]
  rw [smul_add, inv_smul_smul₀ ht]

theorem height_eq_inv_abs (x : V) (hu : ‖x‖ = 1) (hx : x ∉ span ℝ (Set.range r)) :
    C.height x = |C.t x|⁻¹ := by
  have ho : ⟪(C.rows (C.w x) : V), C.normal⟫_ℝ = 0 :=
    (C.t_eq_zero_iff _).mpr (C.rows (C.w x)).property
  have hn := norm_add_eq_sqrt_iff_real_inner_eq_zero.mpr ho
  rw [C.project x hx, norm_smul, Real.norm_eq_abs, abs_inv, hu, mul_one,
    C.norm_normal, one_mul, ← sq] at hn
  rw [height, C.norm_B, ← C.rows_apply, add_comm, ← hn]

theorem signed_height (x : V) (hu : ‖x‖ = 1) (hx : x ∉ span ℝ (Set.range r)) :
    (if C.sgn x then 1 else -1 : ℝ) * C.height x = (C.t x)⁻¹ := by
  rw [C.height_eq_inv_abs x hu hx]
  rcases lt_or_gt_of_ne (mt (C.t_eq_zero_iff x).mp hx) with h | h
  · simp [sgn, h.not_gt, abs_of_neg h]
  · simp [sgn, h, abs_of_pos h]

/-- The same-sign condition makes the height-matching rescaling positive. -/
theorem ratio_pos {x y : V} (hx : x ∉ span ℝ (Set.range r))
    (hy : y ∉ span ℝ (Set.range r)) (hs : C.sgn x = C.sgn y) : 0 < C.t x / C.t y := by
  have hiff : 0 < C.t x ↔ 0 < C.t y := by simpa [sgn] using hs
  rcases lt_or_gt_of_ne (mt (C.t_eq_zero_iff x).mp hx) with h | h
  · exact div_pos_of_neg_of_neg h (lt_of_le_of_ne (not_lt.mp (hiff.not.mp h.not_gt))
      (mt (C.t_eq_zero_iff y).mp hy))
  · exact div_pos h (hiff.mp h)

theorem rescale {x y : V} (hx : x ∉ span ℝ (Set.range r))
    (hy : y ∉ span ℝ (Set.range r)) :
    (C.t x / C.t y) • y = x + (C.rows (C.t x • (C.w y - C.w x)) : V) := by
  have ht := mt (C.t_eq_zero_iff x).mp hx
  rw [map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub,
    ← sub_eq_of_eq_add (C.project y hy).symm, ← sub_eq_of_eq_add (C.project x hx).symm]
  rw [sub_sub_sub_cancel_right, smul_sub, smul_inv_smul₀ ht, div_eq_mul_inv, mul_smul]
  abel

/-- A common translated center gives the replacement formula of §4.3. -/
theorem rescale_center {x y : V} (hux : ‖x‖ = 1) (huy : ‖y‖ = 1)
    (hx : x ∉ span ℝ (Set.range r)) (hy : y ∉ span ℝ (Set.range r))
    (hs : C.sgn x = C.sgn y) (z z' : E)
    (hv : C.w x - ((if C.sgn x then 1 else -1 : ℝ) * C.height x) • z =
      C.w y - ((if C.sgn y then 1 else -1 : ℝ) * C.height y) • z') :
    (C.t x / C.t y) • y = x + (C.rows (-z + (C.height y / C.height x) • z') : V) := by
  have ht := mt (C.t_eq_zero_iff x).mp hx
  have hr : C.t x / C.t y = C.height y / C.height x := by
    have h1 := C.signed_height x hux hx
    have h2 := C.signed_height y huy hy
    rw [hs] at h1
    rw [← inv_div_inv, ← h1, ← h2, mul_div_mul_left _ _ (by split <;> norm_num)]
  rw [C.signed_height x hux hx, C.signed_height y huy hy] at hv
  have hw : C.w y - C.w x = (C.t y)⁻¹ • z' - (C.t x)⁻¹ • z := by
    rw [sub_eq_iff_eq_add.mp hv.symm]
    abel
  rw [C.rescale hx hy, hw, smul_sub, smul_inv_smul₀ ht, ← mul_smul, ← div_eq_mul_inv,
    hr, sub_eq_neg_add]

/-- Matrix in the original ambient coordinates, not in the chosen basis. -/
def D (r : ι → V) (x : V) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun i => (Option.elim i x r).ofLp

variable [DecidableEq ι]

theorem independent_of_det_ne_zero {x : V} (hx : (D r x).det ≠ 0) :
    LinearIndependent ℝ r := by
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Option ι → ℝ)).toLinearMap
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hx).comp some (Option.some_injective ι)

private theorem dot_inner {κ : Type*} [Fintype κ] (x y : EuclideanSpace ℝ κ) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- At the normal row, the cofactor column is the normal scaled by the signed volume. -/
theorem cofactor_normal :
    (D r C.normal).adjugate.col none = (D r C.normal).det • C.normal.ofLp := by
  have hn : D r C.normal *ᵥ C.normal.ofLp = Pi.single none 1 := by
    funext i
    cases i with
    | none =>
      change C.normal.ofLp ⬝ᵥ C.normal.ofLp = _
      rw [dot_inner, Pi.single_eq_same]
      exact C.t_normal
    | some i =>
      change (r i).ofLp ⬝ᵥ C.normal.ofLp = _
      rw [dot_inner, Pi.single_eq_of_ne (by simp)]
      exact C.t_row i
  rw [← mulVec_single_one, ← hn, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- Cofactor expansion for every replacement, even one in the row span. -/
theorem det_eq (x : V) : (D r x).det = (D r C.normal).det * C.t x := by
  have he : (D r C.normal).updateRow none x.ofLp = D r x := by
    ext i j
    cases i <;> simp [D]
  rw [← he, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  change (D r C.normal).adjugate.col none ⬝ᵥ x.ofLp = _
  rw [C.cofactor_normal, smul_dotProduct, smul_eq_mul, dotProduct_comm, dot_inner]
  rfl

omit [DecidableEq ι] in
/-- The Gram matrix of the fixed rows is the same in either Euclidean space. -/
theorem gram_eq :
    let M := Matrix.of fun i => (C.basis.repr (Basis.span C.independent i)).ofLp
    M * Mᵀ = (Matrix.of fun i => (r i).ofLp) * (Matrix.of fun i => (r i).ofLp)ᵀ := by
  intro M
  ext i j
  change (C.basis.repr (Basis.span C.independent i)).ofLp ⬝ᵥ
    (C.basis.repr (Basis.span C.independent j)).ofLp = (r i).ofLp ⬝ᵥ (r j).ofLp
  rw [dot_inner, dot_inner, C.basis.repr.inner_map_map, Basis.span_apply, Basis.span_apply]
  rfl

/-- The square of the Jacobian is the Gram determinant of the fixed rows. -/
theorem det_gram :
    let R := Matrix.of fun i => (r i).ofLp
    (R * Rᵀ).det = C.B.det ^ 2 := by
  intro R
  let M := Matrix.of fun i => (C.basis.repr (Basis.span C.independent i)).ofLp
  have hm : Mᵀ = LinearMap.toMatrix (PiLp.basisFun 2 ℝ ι) (PiLp.basisFun 2 ℝ ι) C.B := by
    ext i j
    rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    change _ = C.basis.repr ((Basis.span C.independent).equivFun.symm (Pi.single j 1)) i
    rw [Basis.equivFun_symm_single]
    rfl
  have hg : M * Mᵀ = R * Rᵀ := C.gram_eq
  rw [← hg, det_mul, det_transpose, ← det_transpose M, hm, LinearMap.det_toMatrix, sq]

theorem abs_det_normal : |(D r C.normal).det| = |C.B.det| := by
  let R := Matrix.of fun i => (r i).ofLp
  let A := D r C.normal
  let e : ι ⊕ Unit ≃ Option ι := (Equiv.optionEquivSumPUnit ι).symm
  have hblock : (A * Aᵀ).submatrix e e =
      fromBlocks (R * Rᵀ) 0 0 (1 : Matrix Unit Unit ℝ) := by
    ext (i | i) (j | j)
    · rfl
    · change (r i).ofLp ⬝ᵥ C.normal.ofLp = 0
      rw [dot_inner]
      exact C.t_row i
    · change C.normal.ofLp ⬝ᵥ (r j).ofLp = 0
      rw [dotProduct_comm, dot_inner]
      exact C.t_row j
    · rw [fromBlocks_apply₂₂, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
      change C.normal.ofLp ⬝ᵥ C.normal.ofLp = 1
      rw [dot_inner]
      exact C.t_normal
  have hd := congrArg Matrix.det hblock
  have hg : (R * Rᵀ).det = C.B.det ^ 2 := C.det_gram
  rw [det_submatrix_equiv_self, det_mul, det_transpose, det_fromBlocks_zero₁₂,
    det_one, mul_one, hg, ← sq] at hd
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hd

include C in
theorem det_ne_zero_iff (x : V) : (D r x).det ≠ 0 ↔ x ∉ span ℝ (Set.range r) := by
  have hb : C.B.det ≠ 0 := (C.rows.trans C.basis.repr.toLinearEquiv).isUnit_det'.ne_zero
  have hn : (D r C.normal).det ≠ 0 := abs_pos.mp (C.abs_det_normal.symm ▸ abs_pos.mpr hb)
  rw [C.det_eq, mul_ne_zero_iff, and_iff_right hn, ne_eq, C.t_eq_zero_iff]

/-- The determinant weight of an arbitrary transverse unit row. -/
theorem abs_det (x : V) (hu : ‖x‖ = 1) (hx : x ∉ span ℝ (Set.range r)) :
    |(D r x).det| = |C.B.det| / Real.sqrt (1 + ‖C.B (C.w x)‖ ^ 2) := by
  change _ = _ / C.height x
  rw [C.det_eq, abs_mul, C.abs_det_normal, C.height_eq_inv_abs x hu hx, div_inv_eq_mul]

theorem abs_det_of_det_ne_zero (x : V) (hu : ‖x‖ = 1) (hx : (D r x).det ≠ 0) :
    |(D r x).det| = |C.B.det| / C.height x := by
  exact C.abs_det x hu ((C.det_ne_zero_iff x).mp hx)

end RowCoordinates

end

end PachSelection

end
