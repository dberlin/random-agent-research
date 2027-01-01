module

public import FaceLogCurvature

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Real Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma log_transport (U V : Matrix ι ι ℝ) (hu : U*Uᵀ = 1) (hu' : Uᵀ*U = 1)
    (hv : V*Vᵀ = 1) (hv' : Vᵀ*V = 1) (x y : ι → ℝ) :
    (∑ i, ∑ j, (Uᵀ*V) i j ^ 2 * (log (x i)-log (y j))) = (∑ i, log (x i)) - ∑ j, log (y j) := by
  let D := Uᵀ*V
  have hd : D*Dᵀ = 1 := by
    unfold D
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,hv,
      Matrix.one_mul,hu']
  have hd' : Dᵀ*D = 1 := by
    unfold D
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,
      Matrix.one_mul,hv']
  have row (i) : (∑ j, (Uᵀ*V) i j ^ 2) = 1 := by
    change (∑ j, D i j ^ 2) = 1
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,ite_true,sq] using
      congrArg (fun M : Matrix ι ι ℝ => M i i) hd
  have col (j) : (∑ i, (Uᵀ*V) i j ^ 2) = 1 := by
    change (∑ i, D i j ^ 2) = 1
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,ite_true,sq] using
      congrArg (fun M : Matrix ι ι ℝ => M j j) hd'
  simp only [mul_sub,sum_sub_distrib,← sum_mul,row,one_mul]
  rw [sum_comm (f := fun i j => (Uᵀ*V) i j ^ 2 * log (y j))]
  simp only [← sum_mul,col,one_mul]

/-- Quadratic lower support for `log det`, without assuming the two
matrices commute. `L` is the explicit inverse of the comparison matrix. -/
theorem log_det_support {A B L : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a : ℝ} (ha : 0 < a) (hl : ∀ v : ι → ℝ, a*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (hl' : ∀ v : ι → ℝ, a*(v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v) (hinv : L*B = 1) :
    ((A-B)*Lᵀ).trace - (∑ i, ∑ j, (A i j-B i j)^2)/(2*a^2) ≤ log A.det - log B.det := by
  obtain ⟨U,hu,hu',_,hU⟩ := spectral_data hA
  obtain ⟨V,hv,hv',hV,_⟩ := spectral_data hB
  let x := hA.eigenvalues
  let y := hB.eigenvalues
  let D := Uᵀ*V
  have hx (i : ι) : a ≤ x i := spectral_lower hA hl i
  have hy (i : ι) : a ≤ y i := spectral_lower hB hl' i
  have hlog : log A.det - log B.det = ∑ i, ∑ j, D i j^2 * (log (x i)-log (y j)) := by
    rw [log_transport U V hu hu' hv hv',show A.det = ∏ i, x i from hA.det_eq_prod_eigenvalues,
      show B.det = ∏ i, y i from hB.det_eq_prod_eigenvalues,
      log_prod (fun i _ => (ha.trans_le (hx i)).ne'),log_prod (fun i _ => (ha.trans_le (hy i)).ne')]
  have hd (i j : ι) : (Uᵀ*(A-B)*V) i j = (x i-y j)*D i j := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hU,Matrix.mul_assoc,Matrix.mul_assoc Uᵀ,hV,
      ← Matrix.mul_assoc Uᵀ V,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    unfold x y D; ring
  have he (i j : ι) : (Uᵀ*L*V) i j = D i j / y j := by
    have hm : Uᵀ*L*V*diagonal y = D := by
      rw [Matrix.mul_assoc,← hV,← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ,hinv,Matrix.mul_one]
    rw [eq_div_iff (ha.trans_le (hy j)).ne',← mul_diagonal,hm]
  have hsq : (∑ i, ∑ j, (A i j-B i j)^2) = ((A-B)*(A-B)ᵀ).trace := by
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.sub_apply,sq]
  rw [hlog,hsq,← sum_transport U V hu hv,← sum_transport U V hu hv (A-B) (A-B)]
  simp only [sum_div,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [hd,he]
  calc
    _ = D i j ^ 2 * ((x i-y j)/y j-(x i-y j)^2/(2*a^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scalar_log_curvature ha (hx i) (hy j)) (sq_nonneg _)

end PachSelection.GramLift
