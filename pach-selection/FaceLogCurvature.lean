module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Real Finset Orthant

/-- The scalar remainder along the segment, with both endpoints bounded
away from zero. -/
lemma scalar_log_curvature {x y a : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    (x-y)/y - (x-y)^2/(2*a^2) ≤ log x - log y := by
  let d := x-y
  let f (t : ℝ) := log (y+t*d) - (t*d)/y + (t*d)^2/(2*a^2)
  have h : f 0 ≤ f 1 := by
    apply endpoint_comparison zero_le_one
    intro t ht
    have hb : a ≤ y+t*d := by
      unfold d
      linarith only [mul_le_mul_of_nonneg_left hx ht.1,
        mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2)]
    have hp := ha.trans_le hb
    have hq := ha.trans_le hy
    have hg := (hasDerivAt_id' t).mul_const d
    have hr := (((hg.const_add y).log hp.ne').sub (hg.div_const y)).add ((hg.pow 2).div_const (2*a^2))
    refine ⟨_,?_,hr⟩
    have hh := mul_nonneg (mul_nonneg ht.1 (sq_nonneg d)) (sub_nonneg.mpr
      (show a^2 ≤ y*(y+t*d) by rw [sq]; exact mul_le_mul hy hb ha.le hq.le))
    norm_num
    apply (div_nonneg hh (mul_nonneg (mul_nonneg hq.le hp.le) (sq_nonneg a))).trans_eq
    field_simp
    ring
  simp only [f,d,zero_mul,one_mul,add_zero,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0),
    show y+(x-y) = x by ring] at h
  linarith only [h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A common coordinate calculation for the trace and the Frobenius
remainder; the two orthogonal bases need not coincide. -/
lemma sum_transport (U V : Matrix ι ι ℝ) (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1)
    (H K : Matrix ι ι ℝ) :
    (∑ i, ∑ j, (Uᵀ*H*V) i j * (Uᵀ*K*V) i j) = (H*Kᵀ).trace := by
  have ht (A B : Matrix ι ι ℝ) : (∑ i, ∑ j, A i j * B i j) = (A*Bᵀ).trace := by
    rfl
  rw [ht,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc (Uᵀ*H),
    ← Matrix.mul_assoc V,hv,Matrix.one_mul,← Matrix.mul_assoc,trace_mul_comm]
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma spectral_data {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, U*Uᵀ = 1 ∧ Uᵀ*U = 1 ∧ A*U = U*diagonal h.eigenvalues ∧
      Uᵀ*A = diagonal h.eigenvalues*Uᵀ := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : U*Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hu' : Uᵀ*U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hd : U * diagonal h.eigenvalues * Uᵀ = A := by
    have h' := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at h'
    rw [← conjTranspose_eq_transpose_of_trivial]; exact h'.symm
  refine ⟨U,hu,hu',?_,?_⟩
  · refine (congrArg (fun M => M * U) hd.symm).trans ?_
    rw [Matrix.mul_assoc,hu',Matrix.mul_one]
  · refine (congrArg (fun M => Uᵀ * M) hd.symm).trans ?_
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu',Matrix.one_mul]

lemma spectral_lower {A : Matrix ι ι ℝ} (h : A.IsHermitian) {a : ℝ}
    (hr : ∀ v : ι → ℝ, a*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) (i : ι) : a ≤ h.eigenvalues i := by
  obtain ⟨U,_,hu,hU,_⟩ := spectral_data h
  let v (j : ι) := U j i
  have hv : v ⬝ᵥ v = 1 := by
    have h' := congrArg (fun M : Matrix ι ι ℝ => M i i) hu
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,ite_true,dotProduct,v] using h'
  have he (j : ι) : (A *ᵥ v) j = U j i * h.eigenvalues i := by
    change (A*U) j i = _
    rw [hU,mul_diagonal]
  have hsum : v ⬝ᵥ A *ᵥ v = h.eigenvalues i := by
    simp only [dotProduct,he,← mul_assoc,← sum_mul]
    change (v ⬝ᵥ v)*h.eigenvalues i = _
    rw [hv,one_mul]
  have hh := hr v
  rwa [hsum,hv,mul_one] at hh

end PachSelection.GramLift
