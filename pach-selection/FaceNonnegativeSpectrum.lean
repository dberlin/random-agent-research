module

public import FaceSignedSpectral
public import FaceLogCurvature

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Real Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}

theorem nonnegative_spectrum (h : X.IsHermitian) (hp : (1-X).PosDef)
    (hn : ∀ i j, 0 ≤ X i j) (i : ι) : |h.eigenvalues i| < 1 := by
  obtain ⟨U,_,hu,hU,_⟩ := spectral_data h
  let v (j : ι) := U j i
  let w (j : ι) := |v j|
  have hv : v ⬝ᵥ v = 1 := by
    have h' := congrArg (fun M : Matrix ι ι ℝ => M i i) hu
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,ite_true,dotProduct,v] using h'
  have hw : w ⬝ᵥ w = 1 := by simpa only [w,dotProduct,← sq,sq_abs] using hv
  have hne : w ≠ 0 := fun e => by simp [e] at hw
  have hx := hp.dotProduct_mulVec_pos hne
  rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,hw,sub_pos] at hx
  have he (j : ι) : (X *ᵥ v) j = U j i * h.eigenvalues i := by
    change (X*U) j i = _
    rw [hU,mul_diagonal]
  have hs : v ⬝ᵥ X *ᵥ v = h.eigenvalues i := by
    simp only [dotProduct,he,← mul_assoc,← sum_mul]
    change (v ⬝ᵥ v)*h.eigenvalues i = _
    rw [hv,one_mul]
  rw [← hs]
  refine lt_of_le_of_lt ?_ hx
  simp only [dotProduct,Matrix.mulVec,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (hn j k)]

theorem nonnegative_lift (h : X.IsHermitian) (hp : (1-X).PosDef)
    (hn : ∀ i j, 0 ≤ X i j) (hz : ∀ i, X i i = 0)
    {c : ℝ} (hc : c ≤ 1.000001) : ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      -0.501*(∑ i, (rowSize X i)^2) + 0.10*(∑ i, (rowSize X i)^3) ≤
        log (1-X).det + log (1+S).det - c*((1-X)*S).trace := by
  have hs (i : ι) := abs_lt.mp (nonnegative_spectrum h hp hn i)
  exact spectral_lift h hz (fun i => (hs i).1.le) (fun i => (hs i).2) hc

end PachSelection.GramLift
