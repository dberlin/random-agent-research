module

public import ChartCentroid
public import ChartExitLaw
public import AngularTangents
public import ChartGaussian

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartConcentration
open Module Real MeasureTheory AngularLoss SignedTangent
open scoped RealInnerProductSpace

section Transfer
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {t k : ℝ}

/-- A cosine attained on the interior of the opposite face. -/
def Realized (B : Basis (Fin n) ℝ E) (i : Fin n) (c : ℝ) :=
  ∃ w ∈ freedCone i, w i = 0 ∧ w ≠ 0 ∧
    √(n:ℝ)*c = exitX (chamberDeformation B 1 0) 1 0 1 i w

private theorem form (B : Basis (Fin n) ℝ E) :
    gramQuadratic (chamberDeformation B 1 0) 1 0 = basisForm B := by
  funext w
  simp only [gramQuadratic, chamber_gram, basisForm, ← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
  rw [sum_inner]
  simp only [real_inner_smul_left]

/-- The same unit face coordinates work in the projective, cap and
entrywise estimates. -/
theorem Realized.face {i : Fin n} {c : ℝ} (h : Realized B i c) :
    ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ x i = 0 ∧ ‖B.equivFun.symm x‖ = 1 ∧
      c = ⟪B i,B.equivFun.symm x⟫ := by
  obtain ⟨w,hw,hwi,hne,he⟩ := h
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from i.pos)
  have hr := sqrt_pos_of_pos hn
  have hne' : B.equivFun.symm w ≠ 0 := by
    rw [← map_zero B.equivFun.symm]
    exact B.equivFun.symm.injective.ne hne
  have hp := norm_pos_iff.mpr hne'
  let x := ‖B.equivFun.symm w‖⁻¹ • w
  refine ⟨x,fun j => ?_,by simp [x,hwi],?_,?_⟩
  · have hwj : 0 ≤ w j := by
      by_cases hji : j = i
      · simp [hji,hwi]
      exact (hw j hji).le
    exact mul_nonneg (inv_nonneg.mpr hp.le) hwj
  · unfold x
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  · rw [exitX,deleteCoord,hwi,zero_smul,sub_zero,chamber_gram,angularW,form,basisForm,
      sqrt_one,div_one,mul_one,sqrt_sq (norm_nonneg _),map_smul,real_inner_smul_right] at he
    unfold x
    rw [map_smul,real_inner_smul_right]
    apply mul_left_cancel₀ hr.ne'
    rw [he,div_eq_mul_inv,mul_assoc]

variable (hn : 3 < n) (hu : ∀ i, ‖B i‖ = 1) (hs : Signed (SignedSurvival.matrix B) 1)
include hn hu hs

/-- Average only over actual exits: the curvature need not hold outside
an interval proved to contain the face. -/
theorem exit_support (i : Fin n) (u v b p : ℝ)
    (h : ∀ c ∈ Set.Ioo (-1:ℝ) 1, Realized B i c →
      u * exitEll n c + v * exitH (n-1) c + b ≤ p * exitPsi n c) :
    u * ChartCentroid.mean B i + v * ⟪B i,B.equivFun.symm (ChartCentroid.mean B)⟫ + b ≤
      p * rayMean (basisForm B) i := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hr := sqrt_pos_of_pos hp
  let D := chamberDeformation B 1 0
  have hM : Signed (gram D 1 0) 1 := by rwa [← SignedSurvival.matrix_eq]
  have hQ : gramQuadratic D 1 0 = basisForm B := form B
  have hi : Integrable (SphericalCovering.density (gramQuadratic D 1 0)) := by
    have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
    rw [hQ]; exact basis_integrable B
  have cmp := conditional_affine_le (by omega) hM (chamber_symmetric B 1 0)
    (chamber_zero_diagonal hu (by norm_num)) (by norm_num) zero_lt_one
    (chamber_quadratic_pos B 1 0) hi i (u/√(n:ℝ)) (v/√(n:ℝ)) b p (by
      intro x hx hw
      have hx' : x ∈ band n := abs_lt.mp ((Real.lt_sqrt (abs_nonneg _)).mpr (by rwa [sq_abs]))
      have hw' : 0 < angularTailWeight n x := mul_pos (div_pos (rad_pos hp hx') hp) (f_pos hp hx')
      let c := x/√(n:ℝ)
      have hc : c ∈ Set.Ioo (-1:ℝ) 1 := by
        constructor
        · simpa [c,lt_div_iff₀ hr] using hx'.1
        · simpa [c,div_lt_iff₀ hr] using hx'.2
      have he : √(n:ℝ)*c = x := mul_div_cancel₀ _ hr.ne'
      have hh := h c hc (by unfold Realized; rw [he]; exact hw)
      apply le_of_mul_le_mul_left _ hw'
      rw [angular_tail_affine hn' hx',mul_left_comm _ p,angular_tail_price hn' hx',mul_comm (q _ _ x)]
      apply (le_div_iff₀ (q_pos hp (by linarith : (2:ℝ) < n-1) hx')).mp
      rw [← he,L_cos hn hc,H_cos hn hc,sqrt_one,one_mul,one_mul,
        ← mul_assoc,div_mul_cancel₀ _ hr.ne',← mul_assoc,div_mul_cancel₀ _ hr.ne',
        mul_div_assoc,← q_total hn]
      rw [← psi_cos hn hc,mul_neg_one] at hh
      exact hh)
  have hm : ChartCentroid.mean B = (√(n:ℝ))⁻¹ • SignedCentroid.chamberL B := by
    ext j; rw [ChartCentroid.mean,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  dsimp only [D] at cmp
  rw [ChartCentroid.angularMean_eq,chamber_gram,show gramQuadratic (chamberDeformation B 1 0) 1 0 =
    basisForm B from hQ] at cmp
  rw [hm,map_smul,real_inner_smul_right,Pi.smul_apply,smul_eq_mul]
  simpa only [div_eq_mul_inv,mul_assoc] using cmp

/-- Concentration data for the actual simplex. Only the scalar price
curvature on the segments from the reference to its exits remains. -/
theorem chamber_means (ht : t ∈ Set.Ico (0:ℝ) 1) (hk : 0 ≤ k)
    (htest : multiplier n t * ((n+1:ℝ)/(n:ℝ)^2) ≤
      2*ChartConcentration.exitH (n-1) t * (1/(ChartConcentration.exitH (n-1) t-t) +
        2*k*ChartConcentration.exitH (n-1) t))
    (hc : ∀ i c, c ∈ Set.Ioo (-1:ℝ) 1 → Realized B i c →
      Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (k/n)) :
    ExitMeans B (referenceAt (by omega) ht hk htest) (ChartCentroid.mean B)
      (rayMean (basisForm B)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ht' : t ∈ Set.Ioo (-1:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) ht.1,ht.2⟩
  let r := referenceAt (by omega : 3 ≤ n) ht hk htest
  have e := exit_support hn hu hs
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  have hB : Continuous B.equivFun.symm := B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  refine ⟨rayMean_sum (hB.norm.pow 2) (basis_integrable B),?_,?_,?_,?_⟩
  · intro i
    have h := e i (-1) 0 ((n:ℝ)⁻¹) 0 (by
      intro c h _
      linarith only [ell_lower hn h])
    linarith only [h]
  · intro i
    rw [zMean,add_sub_cancel]
    exact ChartCentroid.product hs hp i
  · intro i
    let z := zMean B r (ChartCentroid.mean B) i
    let v := 1/(r.h-t) + 2*k*z
    have h := e i 0 v (1-v*r.h-k*z^2) (1/r.ψ) (by
      intro c h hh
      have h₀ := psi_tangent hn ht' h (hc i c h hh)
      change k*(ChartConcentration.exitH (n-1) c-r.h)^2 ≤
        exitPsi n c/r.ψ - 1 - 1/(r.h-t)*(ChartConcentration.exitH (n-1) c-r.h) at h₀
      rw [one_div,inv_mul_eq_div]
      unfold v
      linarith only [h₀,mul_nonneg hk (sq_nonneg (ChartConcentration.exitH (n-1) c-r.h-z))])
    have hm : r.C*(r.l+r.h*r.b) = 1/(r.h-t) := by
      have he := add_pos r.lpos (mul_pos r.hpos r.bpos)
      change 1/((r.h-t)*(r.l+r.h*r.b))*(r.l+r.h*r.b) = _
      rw [← div_div,div_mul_cancel₀ _ he.ne']
    change k*z^2 ≤ r.U z (rayMean (basisForm B) i)
    rw [Reference.U,hm]
    rw [one_div,inv_mul_eq_div] at h
    unfold v z zMean at *
    linarith only [h]
  · intro i
    have h := e i (-1) (-r.b) (r.l+r.b*r.h) 0 (by
      intro c h _
      have h₀ := ell_tangent hn ht' h
      change 0 ≤ exitEll n c-r.l+r.b*(ChartConcentration.exitH (n-1) c-r.h) at h₀
      linarith only [h₀])
    change 0 ≤ r.B (zMean B r (ChartCentroid.mean B) i) (ChartCentroid.mean B i)
    rw [Reference.B,zMean]
    linarith only [h]

/-- The alternative mean test used in dimensions 41–45. A supporting
line to the square suffices, so no moment of the unknown exit law is an input. -/
theorem ell_square (r : Reference n) (i : Fin n) (A : ℝ)
    (h : ∀ c ∈ Set.Ioo (-1:ℝ) 1, Realized B i c →
      (exitEll n c-r.l)^2 ≤ A^2*exitP r c) :
    (ChartCentroid.mean B i-r.l)^2 ≤
      A^2*r.P (zMean B r (ChartCentroid.mean B) i) (ChartCentroid.mean B i)
        (rayMean (basisForm B) i) := by
  let d := ChartCentroid.mean B i-r.l
  have he := exit_support hn hu hs i (2*d-A^2*r.C*r.h) (A^2*r.C*r.l)
    (A^2-2*d*r.l-d^2) (A^2/r.ψ) (by
      intro c hc hw
      have h₀ := h c hc hw
      rw [exitP,div_eq_mul_inv] at h₀
      rw [div_eq_mul_inv]
      linarith only [h₀,sq_nonneg (exitEll n c-r.l-d)])
  rw [Reference.P,Reference.U,Reference.B,zMean,div_eq_mul_inv]
  rw [div_eq_mul_inv] at he
  unfold d at he
  linarith only [he]

end Transfer

/-- A dimension/radius test. No basis or unknown exit means enter this
certificate; the reference need not solve an exact threshold equation. -/
structure Initial (n : ℕ) (r : ℝ) where
  dim : 3 < n
  t : ℝ
  k : ℝ
  ht : t ∈ Set.Ico (0:ℝ) 1
  hk : 0 ≤ k
  test : multiplier n t * ((n+1:ℝ)/(n:ℝ)^2) ≤
      2*ChartConcentration.exitH (n-1) t * (1/(ChartConcentration.exitH (n-1) t-t) +
        2*k*ChartConcentration.exitH (n-1) t)
  curve : ∀ c ∈ Set.Ioo (-1:ℝ) 1, 2*cos r^2-1 ≤ c →
    Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (k/n)
  Δ : ℝ
  e : ℝ
  positive : 0 ≤ e
  checks : let s := referenceAt (by omega : 3 ≤ n) ht hk test
    s.budget (capParameter n r) ≤ Δ ∧ s.eta Δ < 1 ∧
    ((s.fSq Δ/s.Q+s.eta Δ ≤ 1 ∧ s.b*Δ/s.C ≤ e^2) ∨
      ∃ A : ℝ, A^2*s.fSq Δ ≤ e^2 ∧ ∀ c ∈ Set.Ioo (-1:ℝ) 1, 2*cos r^2-1 ≤ c →
        (exitEll n c-s.l)^2 ≤ A^2*exitP s c)

variable {n : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E}

def Initial.ref (h : Initial n r) := referenceAt (by have := h.dim; omega : 3 ≤ n) h.ht h.hk h.test

def Initial.gap (h : Initial n r) := displacement h.ref h.Δ n h.e (cos r^2) 0

/-- The consequences of concentration used by subsequent chart refinements. -/
structure Initial.Window (h : Initial n r) (B : Basis (Fin n) ℝ E) : Prop where
  parameter : ChartGaussian.parameter B ∈ Set.Icc (capParameter n r) (capParameter n r+n*h.gap)
  mean : (∑ i, (ChartCentroid.mean B i-h.ref.l)^2) ≤ h.e^2
  price : (∑ i, h.ref.P (zMean B h.ref (ChartCentroid.mean B) i) (ChartCentroid.mean B i)
    (rayMean (basisForm B) i)) ≤ h.ref.fSq h.Δ

theorem Initial.locate (h : Initial n r) (hb : ∀ i, ‖B i‖ = 1)
    (hc : SignedCondition B r) (hK : 1 < capParameter n r)
    (hbad : price (basisForm B) ≤ regularPrice n (capParameter n r)) :
    h.Window B := by
  have hn := h.dim
  have hp : 0 < (n:ℝ) := by positivity
  have hcos : 0 < cos r ^ 2 := pos_of_mul_pos_right (zero_lt_one.trans hK) hp.le
  have ax := axis_signed hc
  have low {i c} (hw : Realized B i c) : 2*cos r^2-1 ≤ c := by
    obtain ⟨x,hx,_,hnx,rfl⟩ := hw.face
    exact ax.exit_cosine hcos.le hb i x hx hnx
  have hs : Signed (SignedSurvival.matrix B) 1 := by
    intro x
    exact (mul_le_mul_of_nonneg_right hK.le (sq_nonneg _)).trans
      (chamber_signed hc (show capParameter n r = n * cos r ^ 2 from rfl) 0 0 x)
  have m : ExitMeans B h.ref (ChartCentroid.mean B) (rayMean (basisForm B)) :=
    chamber_means hn hb hs h.ht h.hk h.test (fun _ c hc' hw => h.curve c hc' (low hw))
  obtain ⟨hd,he,hcase⟩ := h.checks
  obtain ⟨_,hJ,_⟩ := m.concentration hp hcos ax hbad hd
  have hf := h.ref.small_exits m.price_tangent m.l_tangent m.moment hJ he
  have hm : (∑ i, (ChartCentroid.mean B i-h.ref.l)^2) ≤ h.e^2 := by
    rcases hcase with ⟨hf',he'⟩ | ⟨A,hA,hbound⟩
    · exact (hf.2.2 hf').trans he'
    apply le_trans _ ((mul_le_mul_of_nonneg_left hf.2.1 (sq_nonneg A)).trans hA)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ell_square hn hb hs h.ref i A (fun c hc' hw =>
      hbound c hc' (low hw))
  have hloc := (m.displacement hp hcos ax hbad hd hp.le (gram_initial hb) h.positive hm
    (Or.inr ⟨rfl,rfl⟩)).2
  rw [meanParameter_eq hp] at hloc
  exact ⟨hloc,hm,hf.2.1⟩

end SphericalCovering.ChartConcentration
