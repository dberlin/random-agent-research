module

public import SignedIBP
public import SignedConditional
import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! # The diagonal Gaussian score paired with a chamber difference

`J` is the spectral sign of the actual centered Gram residual, extended by
zero on its kernel. The Gaussian coefficient observable `W` has the same
second moment as the spherical difference of centered exit rows. -/
noncomputable section
namespace SphericalCovering.SignedCross
open MeasureTheory Module Real FrameBudget SignedSurvival SignedIBP SignedLoss
open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t a σ : ℝ}

section Sign
variable (C : Chamber (Fin n) E)

def J := C.op fun k => |C.ev k| / C.ev k

def direction (i j k : Fin n) := J C i k - J C j k

lemma J_mul : J C * C.L = C.H := by
  rw [J,← C.op_ev,C.op_mul,Chamber.H]
  congr 1
  funext k
  by_cases h : C.ev k = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

lemma J_symm (i j : Fin n) : J C i j = J C j i := by
  rw [J,C.op_apply,C.op_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma J_zero (i : Fin n) : ∑ k, J C i k = 0 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hz (a) : C.ev a * ∑ j, C.Q j a = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← C.eigen a]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,C.symm _ _,C.row_zero,zero_mul,Finset.sum_const_zero]
  simp only [J,Chamber.op_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum,mul_assoc]
  rcases mul_eq_zero.mp (hz k) with h|h <;> simp [h]

lemma direction_zero (i j : Fin n) : ∑ k, direction C i j k = 0 := by
  simp only [direction,Finset.sum_sub_distrib,J_zero,sub_zero]

lemma direction_L (i j : Fin n) :
    ∑ k, direction C i j k * (C.L i k-C.L j k) = C.B i j := by
  have h (u v : Fin n) : ∑ k, J C u k*C.L v k = C.H u v := by
    rw [← J_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [C.symm v k]
  simp only [direction,mul_sub,sub_mul,Finset.sum_sub_distrib,h,Chamber.B]
  rw [C.H_symm j i]
  ring

private lemma entry (i k : Fin n) :
    (⟪C.v i,C.v k⟫-C.d*(if i = k then 1 else 0))/C.d =
      C.L i k + C.drift i + C.drift k + (‖C.mean‖^2/C.d - (Fintype.card (Fin n):ℝ)⁻¹) := by
  have hd := C.hd
  rw [C.L_apply]
  unfold Chamber.drift Chamber.centered
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm C.mean (C.v k)]
  field_simp
  ring

end Sign

variable (B : Basis (Fin n) ℝ E)

def row (d : ℝ) (i j k : Fin n) :=
  (⟪B i,B k⟫-d*(if i = k then 1 else 0)) - (⟪B j,B k⟫-d*(if j = k then 1 else 0))

def W (t d : ℝ) (i j : Fin n) (w : Coeff n) :=
  scale n t * (matrix B w i-matrix B w j-d*(w i-w j))

def normalized (i : Fin n) (w : Coeff n) := score B i w / mean B 1 i

def X (C : Chamber (Fin n) E) (t : ℝ) (i j : Fin n) (w : Coeff n) :=
  (c n t/C.d/t) * ∑ k, direction C i j k * normalized B k w

def ξ (C : Chamber (Fin n) E) (B : Basis (Fin n) ℝ E) (t : ℝ) (i j : Fin n) :=
  √(expect B (fun w => X B C t i j w ^ 2))

lemma ξ_nonneg (C : Chamber (Fin n) E) (B : Basis (Fin n) ℝ E) (t : ℝ) (i j : Fin n) :
    0 ≤ ξ C B t i j := sqrt_nonneg _

lemma W_eq (t d : ℝ) (i j : Fin n) (w : Coeff n) :
    W B t d i j w = scale n t * ∑ k, row B d i j k*w k := by
  have h (l : Fin n) : ∑ k, (⟪B l,B k⟫-d*(if l = k then 1 else 0))*w k =
      matrix B w l - d*w l := by
    rw [SignedSurvival.matrix,AngularLoss.chamber_gram,Basis.equivFun_symm_apply,inner_sum]
    simp only [sub_mul,Finset.sum_sub_distrib,real_inner_smul_right,mul_assoc,← Finset.mul_sum,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [W]
  simp only [row,sub_mul (⟪B i,_⟫-_) (⟪B j,_⟫-_),Finset.sum_sub_distrib,h]
  ring

lemma W_smul (t d : ℝ) (i j : Fin n) (r : ℝ) (w : Coeff n) :
    W B t d i j (r • w) = r * W B t d i j w := by
  rw [W_eq,W_eq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (row B d i j _) r,← Finset.mul_sum]
  ring

lemma W_test (t d : ℝ) (i j : Fin n) : Test (W B t d i j) :=
  (Test.const _).mul (((Test.matrix_coord B i).sub (Test.matrix_coord B j)).sub
    ((Test.const _).mul ((Test.coord i).sub (Test.coord j))))

lemma normalized_test (i : Fin n) : Test (normalized B i) := by
  change Test (fun w => score B i w / mean B 1 i)
  simp only [div_eq_mul_inv]
  exact (Test.score_test B i).mul (Test.const _)

lemma projection_test (u : Coeff n) : Test (fun w => ∑ k, u k * normalized B k w) := by
  suffices ∀ s : Finset (Fin n), Test (fun w => ∑ k ∈ s, u k * normalized B k w) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.const (n := n) 0)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((Test.const _).mul (normalized_test B k)).add ih

lemma X_test (C : Chamber (Fin n) E) (t : ℝ) (i j : Fin n) : Test (X B C t i j) :=
  (Test.const _).mul (projection_test B (direction C i j))

variable {B} {C : Chamber (Fin n) E} (hs : AngularLoss.Signed (matrix B) 1)
include hs

lemma expect_sum (i : Fin n) (g : Fin n → Coeff n → ℝ) (hg : ∀ k, Test (g k)) :
    expect B (fun w => ∑ k, g k w) = ∑ k, expect B (g k) := by
  simp only [expect,Finset.sum_mul]
  exact integral_finsetSum _ fun k _ => (hg k).integrable hs i

lemma normalized_coord (i j : Fin n) :
    expect B (fun w => normalized B i w * w j) = if i = j then 1 else 0 := by
  simp only [normalized,div_mul_eq_mul_div,expect_div,score_coord hs]
  split
  · exact div_self (mean_pos hs i).ne'
  exact zero_div _

lemma normalized_cov (i j : Fin n) :
    expect B (fun w => normalized B i w * normalized B j w) =
      (if i = j then 1/mean B 1 i^2 else 0) + ⟪B i,B j⟫ * (1+SignedIBP.C B i j) := by
  have h := score_covariance hs i j
  unfold covariance at h
  simpa only [normalized,expect_div,score_mean hs,zero_div,zero_mul,sub_zero] using h

lemma W_coord (t d : ℝ) (i j k : Fin n) :
    expect B (fun w => normalized B k w * W B t d i j w) = scale n t * row B d i j k := by
  have he (w : Coeff n) : normalized B k w * W B t d i j w =
      scale n t * ∑ l, row B d i j l * (normalized B k w * w l) := by
    rw [W_eq,mul_left_comm,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [expect_mul,expect_sum hs i (fun l w => row B d i j l * (normalized B k w * w l))
    (fun l => (Test.const _).mul ((normalized_test B k).mul (Test.coord l)))]
  simp [expect_mul,normalized_coord hs]

/-- The mixed moment is exactly the pair nuclear statistic. The drift
terms disappear because the sign vanishes on the constant eigenvector. -/
theorem mixed (hv : C.v = ⇑B) (ht : t ∈ SignedTangent.band n) (ht0 : 0 < t)
    (i j : Fin n) : expect B (fun w => X B C t i j w * W B t C.d i j w) = C.B i j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hc : 0 < c n t := by
    have h := SignedTangent.rad_pos hn ht
    rw [c,sub_pos,div_lt_iff₀ hn,one_mul]
    exact sub_pos.mp h
  have hd := C.hd
  have he (w : Coeff n) : X B C t i j w * W B t C.d i j w =
      c n t/C.d/t * ∑ k, direction C i j k*(normalized B k w*W B t C.d i j w) := by
    rw [X,mul_assoc,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [expect_mul,expect_sum hs i (fun k w => direction C i j k*(normalized B k w*W B t C.d i j w))
    (fun k => (Test.const _).mul ((normalized_test B k).mul (W_test B t C.d i j)))]
  simp only [expect_mul,W_coord hs,Finset.mul_sum]
  have hrow (k) : c n t/C.d/t * (direction C i j k*(scale n t * row B C.d i j k)) =
      direction C i j k * (C.L i k-C.L j k) + direction C i j k * (C.drift i-C.drift j) := by
    have h1 := entry C i k
    have h2 := entry C j k
    rw [hv] at h1 h2
    have hh : row B C.d i j k/C.d = C.L i k-C.L j k+(C.drift i-C.drift j) := by
      rw [row,sub_div,h1,h2]
      ring
    rw [← mul_add,← hh,scale]
    field_simp
  simp only [hrow,Finset.sum_add_distrib,← Finset.sum_mul,direction_L,direction_zero,zero_mul,add_zero]

lemma expect_square_nonneg (i : Fin n) (f : Coeff n → ℝ) :
    0 ≤ expect B (fun w => f w^2) := by
  have hn : 0 < (Fintype.card (Fin n):ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hl := AngularLoss.density_law hs (AngularLoss.gram_continuous _ _ _) zero_lt_one hn 0
  exact integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hl.pos w).le

lemma ξ_sq (C : Chamber (Fin n) E) (t : ℝ) (i j : Fin n) :
    ξ C B t i j ^ 2 = expect B (fun w => X B C t i j w ^ 2) :=
  Real.sq_sqrt (expect_square_nonneg hs i _)

/-- Quadratic form for subsequent trace and pointwise estimates. -/
theorem ξ_form (C : Chamber (Fin n) E) (t : ℝ) (i j : Fin n) :
    ξ C B t i j ^ 2 = (c n t/C.d/t)^2 *
      ∑ k, ∑ l, direction C i j k * direction C i j l *
        ((if k = l then 1/mean B 1 k^2 else 0) + ⟪B k,B l⟫ * (1+SignedIBP.C B k l)) := by
  let u := direction C i j
  let f := fun w => ∑ k, u k * normalized B k w
  have hf : Test f := projection_test B u
  have hh (k : Fin n) : expect B (fun w => u k*normalized B k w*f w) =
      ∑ l, u k*u l*((if k = l then 1/mean B 1 k^2 else 0)+⟪B k,B l⟫*(1+SignedIBP.C B k l)) := by
    have h (w) : u k*normalized B k w*f w =
        ∑ l, u k*u l*(normalized B k w*normalized B l w) := by
      unfold f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h]
    rw [expect_sum hs i (fun l w => u k*u l*(normalized B k w*normalized B l w))
      (fun l => (Test.const _).mul ((normalized_test B k).mul (normalized_test B l)))]
    simp only [expect_mul,normalized_cov hs]
  rw [ξ_sq hs]
  have h (w) : X B C t i j w^2 = (c n t/C.d/t)^2 * ∑ k, u k*normalized B k w*f w := by
    change (c n t/C.d/t*f w)^2 = _
    rw [mul_pow,sq (f w),← Finset.sum_mul]
  simp_rw [h]
  rw [expect_mul,expect_sum hs i (fun k w => u k*normalized B k w*f w)
    (fun k => ((Test.const _).mul (normalized_test B k)).mul hf)]
  simp only [hh]
  rfl

/-- Gaussian Cauchy–Schwarz via the discriminant; no division by a
variance, so coincident indices need no exceptional case. -/
theorem cauchy (i : Fin n) {f g : Coeff n → ℝ} (hf : Test f) (hg : Test g) :
    expect B (fun w => f w*g w)^2 ≤
      expect B (fun w => f w^2) * expect B (fun w => g w^2) := by
  have h (x : ℝ) : 0 ≤ expect B (fun w => f w*f w)*(x*x) +
      2*expect B (fun w => f w*g w)*x + expect B (fun w => g w*g w) := by
    have hp := expect_square_nonneg hs i (fun w => x*f w+g w)
    have he (w) : (x*f w+g w)^2 = (x*x)*(f w*f w)+(2*x)*(f w*g w)+g w*g w := by ring
    simp_rw [he] at hp
    have h₁ := (Test.const (x*x)).mul (hf.mul hf)
    have h₂ := (Test.const (2*x)).mul (hf.mul hg)
    rw [expect_add hs i (h₁.add h₂) (hg.mul hg),expect_add hs i h₁ h₂,expect_mul,expect_mul] at hp
    linarith only [hp]
  have hd := discrim_le_zero h
  unfold discrim at hd
  simp only [← sq] at hd
  linarith only [hd]

open AngularLoss ProbabilityTheory SignedConditional SignedScore

omit hs in
lemma W_angular (B : Basis (Fin n) ℝ E) (t a : ℝ) (i j : Fin n) (x : E) :
    W B t (1-a) i j (angularW (chamberDeformation B 0 0) 0 0 1 (B.equivFun x)) =
      Y B t a i x - Y B t a j x := by
  have h : gramQuadratic (chamberDeformation B 0 0) 0 0 (B.equivFun x) = ‖x‖^2 := by
    simp only [gramQuadratic,chamber_gram,LinearEquiv.symm_apply_apply,← real_inner_self_eq_norm_sq]
    have he : (∑ k, B.equivFun x k • B k) = x :=
      (B.equivFun_symm_apply _).symm.trans (B.equivFun.symm_apply_apply x)
    conv_rhs => lhs; rw [← he]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  rw [angularW,W_smul,h,mul_one,sqrt_sq (norm_nonneg _),Y_sub,W,
    SignedSurvival.matrix,chamber_gram,chamber_gram,LinearEquiv.symm_apply_apply]
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Normalization on the chamber and the radial second-moment identity. -/
theorem second (t a : ℝ) (i j : Fin n) :
    (∫ x, (Y B t a i x - Y B t a j x)^2 ∂SignedConditional.law B) =
      expect B (fun w => W B t (1-a) i j w^2) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let H := fun w => W B t (1-a) i j w^2
  have hc : Continuous H := (W_test B t (1-a) i j).cont.pow 2
  let f := fun w => H (angularW (chamberDeformation B 0 0) 0 0 1 w)
  have hf : Measurable f := hc.measurable.comp
    ((measurable_const.div (gramQuadratic_continuous _ _ _).sqrt.measurable).smul measurable_id)
  have he (x : E) : (Y B t a i x - Y B t a j x)^2 = f (B.equivFun x) :=
    congrArg (· ^ 2) (W_angular B t a i j x).symm
  have hp := (SignedCentroid.chamber_integral hs hn).1
  simp_rw [he]
  rw [SignedConditional.law,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← Measure.real_def,(SignedCentroid.chamber_integral hs hn).2 f hf,inv_mul_cancel_left₀ hp.ne']
  exact (angularW_moment (D := chamberDeformation B 0 0) (d := 0) (a := 0) hs hn zero_lt_one
    hc (fun _ => sq_nonneg _) (by intro r w; simp only [H,W_smul,mul_pow])).2

theorem cross (hv : C.v = ⇑B) (hd : C.d = 1-a) (ht : t ∈ SignedTangent.band n) (ht0 : 0 < t)
    (i j : Fin n) (hσ : 0 ≤ σ)
    (hσ₂ : (∫ x, (Y B t a i x - Y B t a j x)^2 ∂SignedConditional.law B) = σ^2) :
    C.B i j ≤ σ * ξ C B t i j := by
  rw [second hs,← hd] at hσ₂
  have h := cauchy hs i (X_test B C t i j) (W_test B t C.d i j)
  rw [mixed hs hv ht ht0 i j,← ξ_sq hs,hσ₂,mul_comm,← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg hσ (ξ_nonneg _ _ _ _ _))

end SphericalCovering.SignedCross
end
