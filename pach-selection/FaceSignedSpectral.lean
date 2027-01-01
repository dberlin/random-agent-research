module

public import FaceSignedModes

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X U : Matrix ι ι ℝ}

/-- The same real orthogonal change of basis is used on the covariance
and on the added modes, including repeated eigenvalues. -/
def rotate (U : Matrix ι ι ℝ) (x : ι → ℝ) := U * diagonal x * Uᵀ

lemma rotate_entry (U : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    rotate U x i i = ∑ j, (U i j)^2 * x j := by
  rw [rotate,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [mul_diagonal,transpose_apply]; ring

lemma rotate_one (h : U * Uᵀ = 1) : rotate U (fun _ => 1) = 1 := by
  rw [rotate,diagonal_one,mul_one,h]

lemma rotate_mul (h : Uᵀ * U = 1) (x y : ι → ℝ) :
    rotate U x * rotate U y = rotate U (fun i => x i * y i) := by
  unfold rotate
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * diagonal x),h,mul_one,
    Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma rotate_det (h : U * Uᵀ = 1) (x : ι → ℝ) : (rotate U x).det = ∏ i, x i := by
  have hh : U.det * Uᵀ.det = 1 := by rw [← det_mul,h,det_one]
  rw [rotate,det_mul,det_mul,mul_comm U.det,mul_assoc,hh,mul_one,det_diagonal]

lemma rotate_trace (h : Uᵀ * U = 1) (x : ι → ℝ) : (rotate U x).trace = ∑ i, x i := by
  rw [rotate,Matrix.trace_mul_comm,← Matrix.mul_assoc,h,one_mul]
  simp [Matrix.trace]

lemma rotate_sub (h : U * Uᵀ = 1) (x : ι → ℝ) :
    1 - rotate U x = rotate U (fun i => 1-x i) := by
  have hd : diagonal (fun i => 1-x i) = (1 : Matrix ι ι ℝ) - diagonal x := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [rotate,rotate,hd,Matrix.mul_sub,mul_one,Matrix.sub_mul,h]

lemma rotate_add (h : U * Uᵀ = 1) (x : ι → ℝ) :
    1 + rotate U x = rotate U (fun i => 1+x i) := by
  have hd : diagonal (fun i => 1+x i) = (1 : Matrix ι ι ℝ) + diagonal x := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [rotate,rotate,hd,Matrix.mul_add,mul_one,Matrix.add_mul,h]

def rowSize (X : Matrix ι ι ℝ) (i : ι) := √(∑ j, X i j ^ 2)

omit [DecidableEq ι] in
lemma rowSize_sq (X : Matrix ι ι ℝ) (i : ι) : rowSize X i ^ 2 = ∑ j, X i j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma correction_defect {x : ℝ} (hx : x < 1) :
    0 ≤ 1-1/(1+correctionMode x) ∧ 1-1/(1+correctionMode x) ≤ 1000*x^2 := by
  unfold correctionMode
  split
  next h =>
    have hd : 0 < 1-x := sub_pos.mpr hx
    have he : 1+x/(1-x) = 1/(1-x) := by field_simp; ring
    rw [he,one_div,one_div,inv_inv,sub_sub_cancel]
    have hn : 0 ≤ x := le_trans (by norm_num) h
    exact ⟨hn,by linarith only [mul_le_mul_of_nonneg_left h hn]⟩
  next =>
    rw [add_zero,div_one,sub_self]
    exact ⟨le_rfl,by positivity⟩

/-- Besides the log-determinant certificate, the correction controls the
inverse-diagonal defect on every subset, including the light high-row set. -/
theorem spectral_lift_with_defect (hX : X.IsHermitian) (hz : ∀ i, X i i = 0)
    (hx : ∀ i, -1 ≤ hX.eigenvalues i) (hx' : ∀ i, hX.eigenvalues i < 1)
    {c : ℝ} (hc : c ≤ 1.000001) : ∃ S L : Matrix ι ι ℝ, S.PosSemidef ∧ L*(1+S) = 1 ∧
      (∀ J : Finset ι, (∑ i ∈ J, (1-L i i)) ≤ 1000*(∑ i, (rowSize X i)^2)) ∧
      -0.501*(∑ i, (rowSize X i)^2) + 0.10*(∑ i, (rowSize X i)^3) ≤
        log (1-X).det + log (1+S).det - c*((1-X)*S).trace := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  let x := hX.eigenvalues
  let y i := correctionMode (x i)
  have hr : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hl : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have he : X = rotate U x := by
    have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at h
    rw [rotate,← conjTranspose_eq_transpose_of_trivial]
    exact h
  have hd : (diagonal y).PosSemidef := Matrix.PosSemidef.diagonal
    (fun i => correctionMode_nonneg (hx' i))
  have hs : (rotate U y).PosSemidef := by
    rw [rotate,← conjTranspose_eq_transpose_of_trivial]
    exact hd.mul_mul_conjTranspose_same U
  have h₁ (i : ι) : (∑ j, U i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hr
    simpa [Matrix.mul_apply,sq] using h
  have h₂ (j : ι) : (∑ i, U i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M j j) hl
    simpa [Matrix.mul_apply,sq] using h
  have h₃ (i : ι) : (∑ j, U i j ^ 2 * x j ^ 2) = rowSize X i ^ 2 := by
    have hh : Xᵀ = X := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.eq
    calc
      _ = (X*X) i i := by rw [he,rotate_mul hl,rotate_entry]; simp only [sq]
      _ = (X*Xᵀ) i i := by rw [hh]
      _ = _ := by rw [rowSize_sq]; simp only [Matrix.mul_apply,transpose_apply,sq]
  have h₄ : ∑ i, x i = 0 := by rw [← rotate_trace hl,← he]; simp [Matrix.trace,hz]
  have ha : 1-X = rotate U (fun i => 1-x i) := by rw [he,rotate_sub hr]
  let z i := 1/(1+y i)
  have hez (i : ι) : z i*(1+y i) = 1 := by
    have hy : 0 ≤ y i := correctionMode_nonneg (hx' i)
    exact div_mul_cancel₀ _ (by positivity)
  have hinv : rotate U z * (1+rotate U y) = 1 := by
    rw [rotate_add hr,rotate_mul hl,show (fun i => z i*(1+y i)) = (fun _ => 1) from funext hez,
      rotate_one hr]
  have hdef (i : ι) : 1-rotate U z i i ≤ 1000*rowSize X i^2 := by
    have hd : 1-rotate U z i i = ∑ j, U i j^2*(1-z j) := by
      rw [rotate_entry]
      simp only [mul_sub,mul_one,sum_sub_distrib,h₁]
    rw [hd,← h₃,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left (correction_defect (hx' j)).2 (sq_nonneg _)
  refine ⟨rotate U y,rotate U z,hs,hinv,fun J => ?_,?_⟩
  · refine (sum_le_sum fun i _ => hdef i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun _ _ _ => sq_nonneg _)) (by norm_num)
  rw [ha,rotate_mul hl,rotate_add hr,rotate_det hr,rotate_det hr,rotate_trace hl]
  exact lifted_modes (fun i j => U i j ^ 2) x (rowSize X) (fun _ _ => sq_nonneg _) h₁ h₂
    (fun _ => Real.sqrt_nonneg _) h₃ hx hx' h₄ hc

theorem spectral_lift (hX : X.IsHermitian) (hz : ∀ i, X i i = 0)
    (hx : ∀ i, -1 ≤ hX.eigenvalues i) (hx' : ∀ i, hX.eigenvalues i < 1)
    {c : ℝ} (hc : c ≤ 1.000001) : ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      -0.501*(∑ i, (rowSize X i)^2) + 0.10*(∑ i, (rowSize X i)^3) ≤
        log (1-X).det + log (1+S).det - c*((1-X)*S).trace := by
  obtain ⟨S,_,hs,_,_,h⟩ := spectral_lift_with_defect hX hz hx hx' hc
  exact ⟨S,hs,h⟩

end PachSelection.GramLift
