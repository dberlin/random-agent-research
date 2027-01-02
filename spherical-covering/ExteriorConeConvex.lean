module

public import ExteriorConeRegions
public import ExteriorConeIntegrate
import all ExteriorConeIntegrate

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set ConeTransfer

variable {s : Strip} {n : ℕ} {K T x t : ℝ}

/-- The negative tail has *oriented* upper bounds for the two signs of the
auxiliary. Neither bound is itself required to be nonnegative. -/
structure Oriented (s : Strip) (P W V jp jm : ℝ) : Prop where
  nonneg : 0 ≤ P
  weight : 0 ≤ W
  first : V^2 ≤ s.b.av*P*W
  second : (max 0 (max jp jm))^2 ≤ s.b.aj*P*W

/-- Supporting half-spaces of the one-sided geometric mean cone. -/
private def Supports (a P W σ U : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → (2*r*σ)*U ≤ a*P + r^2*W

private theorem supports_iff {a P W σ U : ℝ} (ha : 0 ≤ a*P) (hw : 0 ≤ W) :
    Supports a P W σ U ↔ σ*U ≤ √(a*P*W) := by
  constructor
  · intro h
    rcases le_or_gt (σ*U) 0 with hu|hu
    · exact hu.trans (sqrt_nonneg _)
    apply le_sqrt_of_sq_le
    rcases hw.eq_or_lt with he|hw'
    · subst W
      have h' := h ((a*P+1)/(2*(σ*U))) (by positivity)
      rw [mul_zero,add_zero] at h'
      have e : 2*((a*P+1)/(2*(σ*U)))*σ*U = a*P+1 := by
        rw [mul_assoc _ σ U,mul_comm 2,mul_assoc,div_mul_cancel₀ _ (mul_pos two_pos hu).ne']
      linarith only [e,h']
    have h' := h (σ*U/W) (by positivity)
    field_simp at h'
    linarith only [h']
  intro h r hr
  rw [sqrt_mul ha] at h
  have e := sq_nonneg (√(a*P)-r*√W)
  rw [sub_sq,mul_pow,sq_sqrt ha,sq_sqrt hw] at e
  linarith only [e,mul_le_mul_of_nonneg_left h hr]

private theorem oriented_iff {P W V jp jm : ℝ} (hp : 0 ≤ P) (hw : 0 ≤ W) :
    Oriented s P W V jp jm ↔ Supports s.b.av P W (-1) V ∧ Supports s.b.av P W 1 V ∧
      Supports s.b.aj P W 1 jp ∧ Supports s.b.aj P W 1 jm := by
  have hv := mul_nonneg (show 0 ≤ s.b.av by cases s <;> norm_num [Strip.b]) hp
  have hj := mul_nonneg (show 0 ≤ s.b.aj by cases s <;> norm_num [Strip.b]) hp
  rw [supports_iff hv hw,supports_iff hv hw,supports_iff hj hw,supports_iff hj hw,
    neg_one_mul,one_mul,one_mul,one_mul,neg_le]
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := (Real.sq_le (mul_nonneg hv hw)).mp h.first
    exact ⟨hl,hr,(max_le_iff.mp (max_le_iff.mp (le_sqrt_of_sq_le h.second)).2)⟩
  rintro ⟨hl,hr,hp',hm'⟩
  exact ⟨hp,hw,(Real.sq_le (mul_nonneg hv hw)).mpr ⟨hl,hr⟩,
    (Real.sq_le (mul_nonneg hj hw)).mpr
      ⟨(neg_nonpos.mpr (sqrt_nonneg _)).trans (le_max_left _ _),
        max_le (sqrt_nonneg _) (max_le hp' hm')⟩⟩

private theorem Supports.mix {a P W U P' W' U' σ r : ℝ} (h : Supports a P W σ U)
    (h' : Supports a P' W' σ U') (hr : r ∈ Icc (0:ℝ) 1) :
    Supports a ((1-r)*P+r*P') ((1-r)*W+r*W') σ ((1-r)*U+r*U') := by
  intro b hb
  linarith only [mul_le_mul_of_nonneg_left (h b hb) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (h' b hb) hr.1]

theorem Oriented.mix {P W V jp jm P' W' V' jp' jm' r : ℝ}
    (h : Oriented s P W V jp jm) (h' : Oriented s P' W' V' jp' jm') (hr : r ∈ Icc (0:ℝ) 1) :
    Oriented s ((1-r)*P+r*P') ((1-r)*W+r*W') ((1-r)*V+r*V')
      ((1-r)*jp+r*jp') ((1-r)*jm+r*jm') := by
  have pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ (1-r)*u+r*v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hu) (mul_nonneg hr.1 hv)
  obtain ⟨hl,hu,hp,hm⟩ := (oriented_iff h.nonneg h.weight).mp h
  obtain ⟨hl',hu',hp',hm'⟩ := (oriented_iff h'.nonneg h'.weight).mp h'
  exact (oriented_iff (pos h.nonneg h'.nonneg) (pos h.weight h'.weight)).mpr
    ⟨hl.mix hl' hr,hu.mix hu' hr,hp.mix hp' hr,hm.mix hm' hr⟩

/-- Separate affinity suffices; the two interpolation parameters may interact. -/
def BoxAffine (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ a b v r, f ((1-r)*a+r*b) v = (1-r)*f a v+r*f b v) ∧
  (∀ u c d r, f u ((1-r)*c+r*d) = (1-r)*f u c+r*f u d)

/-- Interpolate first in the second parameter, then in the first. -/
theorem Oriented.corners {P W V jp jm : ℝ → ℝ → ℝ} {a b c d u v : ℝ}
    (hP : BoxAffine P) (hW : BoxAffine W) (hV : BoxAffine V)
    (hp : BoxAffine jp) (hm : BoxAffine jm)
    (hac : Oriented s (P a c) (W a c) (V a c) (jp a c) (jm a c))
    (had : Oriented s (P a d) (W a d) (V a d) (jp a d) (jm a d))
    (hbc : Oriented s (P b c) (W b c) (V b c) (jp b c) (jm b c))
    (hbd : Oriented s (P b d) (W b d) (V b d) (jp b d) (jm b d))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc c d) :
    Oriented s (P u v) (W u v) (V u v) (jp u v) (jm u v) := by
  rw [← segment_eq_Icc (hu.1.trans hu.2),segment_eq_image] at hu
  rw [← segment_eq_Icc (hv.1.trans hv.2),segment_eq_image] at hv
  obtain ⟨r,hr,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  simp only [smul_eq_mul,hP.1,hW.1,hV.1,hp.1,hm.1,hP.2,hW.2,hV.2,hp.2,hm.2]
  exact (hac.mix had hq).mix (hbc.mix hbd hq) hr

/-- Ray expectation tilted by `Z / z`, with `z` the ray expectation of `Z`. -/
def zMean (n : ℕ) (x : ℝ) (U : ℝ → ℝ) :=
  rayAverage n x (fun y => angularZ n x y * U y) / (angularN n x / angularM n x)

def ZIntegrable (n : ℕ) (x : ℝ) (U : ℝ → ℝ) :=
  IntegrableOn (fun y => angularZ n x y * U y * angularKernel n x y) (Ioi 0)

theorem ZIntegrable.rayS (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    {U : ℝ → ℝ} (hU : Continuous U) : ZIntegrable n x (fun y => U (rayS n K T x y)) := by
  simpa only [ZIntegrable,AngularLoss.rayS,rayY,mul_assoc] using Diagonal.integrable hn hx
    (f := fun z => z.1*U (T*z.1+√K*z.2/n)) (by fun_prop)

theorem zMean_const (hz : 0 < angularN n x / angularM n x) (c : ℝ) :
    zMean n x (fun _ => c) = c := by
  unfold zMean rayAverage
  simp only [mul_comm _ c,mul_assoc c,integral_const_mul]
  rw [div_eq_iff hz.ne',mul_div_assoc]
  rfl

private theorem zMean_linear_le {P W U : ℝ → ℝ} {a b c : ℝ}
    (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (hz : 0 < angularN n x / angularM n x)
    (hP : ZIntegrable n x P) (hW : ZIntegrable n x W) (hU : ZIntegrable n x U)
    (h : ∀ y, 0 < y → c*U y ≤ a*P y+b*W y) :
    c*zMean n x U ≤ a*zMean n x P+b*zMean n x W := by
  unfold ZIntegrable at hP hW hU
  have hm := mass_pos_ray hn hx
  have hxx := sub_pos.mp (SignedTangent.rad_pos (by linarith) hx)
  have hi := integral_mono_ae (hU.const_mul c) ((hP.const_mul a).add (hW.const_mul b)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hw : 0 ≤ angularKernel n x y := rpow_nonneg (radicand_pos hxx y).le _
    have hZ : 0 ≤ angularZ n x y := inv_nonneg.mpr (sqrt_nonneg _)
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right (h y hy) (mul_nonneg hZ hw)])
  simp only [Pi.add_apply] at hi
  rw [integral_add (hP.const_mul a) (hW.const_mul b),integral_const_mul,
    integral_const_mul,integral_const_mul] at hi
  simpa only [zMean,rayAverage,add_div,mul_div_assoc] using
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hi hm.le) hz.le

/-- Only first moments are needed, including when one of the lower bounds vanishes. -/
theorem Oriented.zMean {P W V jp jm : ℝ → ℝ}
    (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (hz : 0 < angularN n x / angularM n x)
    (hP : ZIntegrable n x P) (hW : ZIntegrable n x W) (hV : ZIntegrable n x V)
    (hp : ZIntegrable n x jp) (hm : ZIntegrable n x jm)
    (h : ∀ y, 0 < y → Oriented s (P y) (W y) (V y) (jp y) (jm y)) :
    Oriented s (Cone.zMean n x P) (Cone.zMean n x W) (Cone.zMean n x V)
      (Cone.zMean n x jp) (Cone.zMean n x jm) := by
  have pos {U : ℝ → ℝ} (hu : ZIntegrable n x U) (hu' : ∀ y, 0 < y → 0 ≤ U y) :
      0 ≤ Cone.zMean n x U := by
    simpa using zMean_linear_le (c := 0) (a := 1) (b := 0) hn hx hz hu hu hu
      (fun y hy => by simpa using hu' y hy)
  have avg {U : ℝ → ℝ} {a σ : ℝ} (hu : ZIntegrable n x U)
      (hs : ∀ y, 0 < y → Supports a (P y) (W y) σ (U y)) :
      Supports a (Cone.zMean n x P) (Cone.zMean n x W) σ (Cone.zMean n x U) :=
    fun r hr => zMean_linear_le hn hx hz hP hW hu (fun y hy => hs y hy r hr)
  have hs (y : ℝ) (hy : 0 < y) :=
    (oriented_iff (h y hy).nonneg (h y hy).weight).mp (h y hy)
  exact (oriented_iff (pos hP (fun y hy => (h y hy).nonneg))
    (pos hW (fun y hy => (h y hy).weight))).mpr
    ⟨avg hV (fun y hy => (hs y hy).1),avg hV (fun y hy => (hs y hy).2.1),
      avg hp (fun y hy => (hs y hy).2.2.1),avg hm (fun y hy => (hs y hy).2.2.2)⟩

/-- Apply the scalar test on the unit interval to the projected ray. -/
theorem Oriented.zMean_rayS {P W V jp jm : ℝ → ℝ} (hs : s.Covers n K)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band n)
    (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) (hz : 0 < angularN n x / angularM n x)
    (hP : Continuous P) (hW : Continuous W) (hV : Continuous V)
    (hp : Continuous jp) (hm : Continuous jm)
    (h : ∀ u ∈ Icc (0:ℝ) 1, Oriented s (P u) (W u) (V u) (jp u) (jm u)) :
    let S := rayS n K T x
    Oriented s (Cone.zMean n x (fun y => P (S y))) (Cone.zMean n x (fun y => W (S y)))
      (Cone.zMean n x (fun y => V (S y))) (Cone.zMean n x (fun y => jp (S y)))
      (Cone.zMean n x (fun y => jm (S y))) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hxx := sub_pos.mp (SignedTangent.rad_pos (by linarith) hx)
  exact Oriented.zMean hn hx hz (.rayS hn hx hP) (.rayS hn hx hW) (.rayS hn hx hV)
    (.rayS hn hx hp) (.rayS hn hx hm) (fun _ hy => h _ (rayS_mem hs hT hxx hf hy.le))

theorem Oriented.aux_sq {P W V jp jm J : ℝ} (h : Oriented s P W V jp jm)
    (hm : -jm ≤ J) (hp : J ≤ jp) : J^2 ≤ s.b.aj*P*W := by
  refine (sq_le_sq' ?_ ?_).trans h.second
  · exact (neg_le_neg ((le_max_right jp jm).trans (le_max_right _ _))).trans hm
  exact hp.trans ((le_max_left jp jm).trans (le_max_right _ _))

/-- Undo the common normalization by `y₀` and enlarge the two lower bounds. -/
theorem Oriented.point {P W V jp jm y₀ : ℝ} {hs : s.Covers n K}
    (h : Oriented s P W V jp jm) (hz : 0 < angularN n x / angularM n x) (hy : 0 < y₀)
    (hp : y₀*P ≤ (actual hs t).cost n K (centerPrice s n K) T x)
    (hw : y₀*W ≤ 1+s.b.ap*rayExcess n K (centerPrice s n K) t x)
    (hv : |rayV n K T x| * (angularN n x/angularM n x) ≤ y₀*V)
    (hm : -jm ≤ (actual hs t).aux s n K T x / y₀)
    (hj : (actual hs t).aux s n K T x / y₀ ≤ jp) : Point hs t T x := by
  have hP := (mul_nonneg hy.le h.nonneg).trans hp
  have bound (a : ℝ) (ha : 0 ≤ a) : y₀^2*(a*P*W) ≤
      a*(1+s.b.ap*rayExcess n K (centerPrice s n K) t x)*
        (actual hs t).cost n K (centerPrice s n K) T x := by
    rw [show y₀^2*(a*P*W) = a*(y₀*W)*(y₀*P) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw ha) hp (mul_nonneg hy.le h.nonneg)
      (mul_nonneg ha ((mul_nonneg hy.le h.weight).trans hw))
  refine ⟨hP,?_,?_⟩
  · rw [← sq_abs,abs_mul,abs_of_pos hz]
    refine (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hz.le) hv 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h.first (sq_nonneg _)).trans
      (bound _ (by cases s <;> norm_num [Strip.b]))
  have hu := mul_le_mul_of_nonneg_left (h.aux_sq hm hj) (sq_nonneg y₀)
  rw [← mul_pow,mul_div_cancel₀ _ hy.ne'] at hu
  exact hu.trans (bound _ (by cases s <;> norm_num [Strip.b]))

end SphericalCovering.AngularLoss.Exterior.C16.Cone
