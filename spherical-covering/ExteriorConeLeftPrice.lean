module

public import ExteriorConeWeight
public import ExteriorConeConvex
public import ExteriorConeTilt
import all ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set SignedTangent ConeTransfer Diagonal
open scoped Classical

variable {s : Strip} {n : ℕ} {K T x d : ℝ}

/-- Lower price after normalizing by the exit scale. The first strip keeps
its mixed term; the other strips use the nonpositive tilt penalty. -/
def leftPrice (s : Strip) (n : ℕ) (K T d : ℝ) (φ : Fields) (l m u : ℝ) :=
  let V := fun v => φ.C v + φ.g T
  let A := n*regularA n K
  let B := V u + (1-1/(n:ℝ))*φ.H u
  if s = .first then
    B + m*(A*V u-φ.H u) + l*(centerPrice s n K-1.00001-0.001*√K)
  else
    B + l*(tiltPenalty A V φ.H u-d/n+centerPrice s n K-1.00001)

private lemma scaled_mean (hz : 0 < angularN n x/angularM n x) (r : ℝ) (U : ℝ → ℝ) :
    r*(angularN n x/angularM n x)*zMean n x U =
      rayAverage n x (fun y => r*angularZ n x y*U y) := by
  rw [zMean,mul_assoc,mul_div_cancel₀ _ hz.ne']
  simp only [rayAverage,mul_assoc,integral_const_mul,mul_div_assoc]

/-- Split the cost into the signed first moment, the tilted main term, and
an ordinary mixed moment using `Y = X + (-x)√K Z`. -/
private lemma left_cost (φ : Fields) (hs : s.Covers n K) (hx : x ∈ band n)
    (hz : 0 < angularN n x/angularM n x) (T c : ℝ) :
    let S := rayS n K T x
    let V := fun v => φ.C v + φ.g T
    φ.cost n K c T x = tangentValue n c x - φ.F T +
      (1-1/(n:ℝ))*rayAverage n x (fun y => √K*(x+y)*angularZ n x y*φ.H (S y)) +
      exitScale n K x*zMean n x (fun y => V (S y)+(1-1/(n:ℝ))*φ.H (S y)) +
      rayAverage n x (fun y => T*angularZ n x y*(n*regularA n K*V (S y)-φ.H (S y))) := by
  intro S V
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have hH := φ.hH
  have hV : Continuous V := φ.hC.add continuous_const
  let R (z : ℝ × ℝ) := T*z.1+√K*z.2/n
  let X (z : ℝ × ℝ) := √K*(x*z.1+z.2)*φ.H (R z)
  let B (z : ℝ × ℝ) := (-x)*√K*z.1*(V (R z)+(1-1/(n:ℝ))*φ.H (R z))
  let W (z : ℝ × ℝ) := T*z.1*(n*regularA n K*V (R z)-φ.H (R z))
  have hX : Continuous X := by unfold X R; fun_prop
  have hB : Continuous B := by unfold B R; fun_prop
  have hW : Continuous W := by unfold W R; fun_prop
  have he : φ.cost n K c T x = tangentValue n c x - avg n x
      (fun z => W z + 1*B z + (1-1/(n:ℝ))*X z + (-φ.F T)*1)*(-1) := by
    rw [mul_neg_one]
    unfold Fields.cost avg bracket rayAverage
    rw [← neg_div,← integral_neg]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hv : rayV n K T x = √K*x-n*regularA n K*T := by
      rw [rayV,mul_sub,← mul_assoc,mul_div_cancel₀ _ hk.ne']
    dsimp only [X,B,W,R,V,rayS,rayY]
    rw [hv]
    ring
  rw [he,avg_add hn hx (by fun_prop) continuous_const,avg_add hn hx (by fun_prop) hX,
    avg_add hn hx hW hB,avg_one hn hx,exitScale,scaled_mean hz]
  have ex : avg n x X = rayAverage n x (fun y => √K*(x+y)*angularZ n x y*φ.H (S y)) := by
    simp only [avg,bracket,X,R,S,rayAverage,rayS,rayY,mul_assoc,add_mul]
  have eb : avg n x B = rayAverage n x (fun y => (-x)*√K*angularZ n x y*
      (V (S y)+(1-1/(n:ℝ))*φ.H (S y))) := by
    simp only [avg,bracket,B,R,S,rayAverage,rayS,rayY,mul_assoc]
  have ew : avg n x W = rayAverage n x (fun y => T*angularZ n x y*
      (n*regularA n K*V (S y)-φ.H (S y))) := by
    simp only [avg,bracket,W,R,S,rayAverage,rayS,rayY,mul_assoc]
  rw [ex,eb,ew]
  ring

private lemma mean_affine {U V : ℝ → ℝ} (hU : ZIntegrable n x U)
    (hV : ZIntegrable n x V) (a : ℝ) :
    zMean n x (fun y => U y+a*V y) = zMean n x U+a*zMean n x V := by
  unfold ZIntegrable at hU hV
  unfold zMean rayAverage
  simp only [mul_add,add_mul,mul_left_comm (angularZ n x _) a,mul_assoc a,
    integral_add hU (hV.const_mul a),integral_const_mul,add_div,mul_div_assoc]

theorem leftPrice_lower (φ : Fields) (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ band n) (hx₀ : x ≤ -2) (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    (hF : φ.F T ≤ 1.00001)
    (hX : (if s = .first then -0.001*√K else 0) ≤ (1-1/(n:ℝ))*rayAverage n x
      (fun y => √K*(x+y)*angularZ n x y*φ.H (rayS n K T x y)))
    (hd : s ≠ .first → ∀ u ∈ Icc (0:ℝ) 1,
      |tiltPenalty (n*regularA n K) (fun v => φ.C v + φ.g T) φ.H u| ≤ d) :
    exitScale n K x*zMean n x (fun y => leftPrice s n K T d φ (1/exitScale n K x)
      (T/((-x)*√K)) (rayS n K T x y)) ≤ φ.cost n K (centerPrice s n K) T x := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  obtain ⟨ha,hb⟩ := negative_ratio hn hx hx₀
  have hz : 0 < angularN n x/angularM n x := zero_lt_one.trans_le (ha.trans hb)
  have hy := scale_pos hs hx hx₀
  have hu : 0 < (-x)*√K := mul_pos (by linarith) (sqrt_pos.mpr (zero_lt_one.trans hs.2.1))
  let S := rayS n K T x
  let V := fun v => φ.C v + φ.g T
  let A := n*regularA n K
  let B (u : ℝ) := V u + (1-1/(n:ℝ))*φ.H u
  let W (u : ℝ) := A*V u-φ.H u
  let D := tiltPenalty A V φ.H
  let m := T/((-x)*√K)
  let c := centerPrice s n K
  have hH := φ.hH
  have hV : Continuous V := φ.hC.add continuous_const
  have hB : Continuous B := by unfold B; fun_prop
  have hW : Continuous W := by unfold W; fun_prop
  have hD : Continuous D := by unfold D tiltPenalty; fun_prop
  have hi {U : ℝ → ℝ} (h : Continuous U) : ZIntegrable n x (fun y => U (S y)) :=
    ZIntegrable.rayS hn hx h
  have hcost := left_cost φ hs hx hz T c
  change φ.cost n K c T x = tangentValue n c x - φ.F T + (1-1/(n:ℝ))*rayAverage n x
      (fun y => √K*(x+y)*angularZ n x y*φ.H (S y)) + exitScale n K x*zMean n x
      (fun y => B (S y)) + rayAverage n x (fun y => T*angularZ n x y*W (S y)) at hcost
  have hf : c ≤ tangentValue n c x := price_floor hs hx
  rw [hcost]
  by_cases h : s = .first
  · simp only [ite_eq_left h] at hX
    change exitScale n K x*zMean n x (fun y => leftPrice s n K T d φ (1/exitScale n K x) m (S y)) ≤ _
    simp only [leftPrice,ite_eq_left h]
    have hBW : Continuous (fun u => B u+m*W u) := by fun_prop
    have hc : Continuous (fun _ : ℝ => c-1.00001-0.001*√K) := continuous_const
    rw [mean_affine (hi hBW) (hi hc),mean_affine (hi hB) (hi hW),zMean_const hz,
      mul_add,← mul_assoc (exitScale n K x) (1/exitScale n K x),mul_one_div_cancel hy.ne',
      mul_add,← mul_assoc (exitScale n K x) m]
    have he : exitScale n K x*m = T*(angularN n x/angularM n x) := by
      rw [exitScale,mul_right_comm,show (-x)*√K*m = T from mul_div_cancel₀ _ hu.ne']
    rw [he,scaled_mean hz]
    linarith only [hf,hF,hX]
  · simp only [ite_eq_right h] at hX
    have ht : zMean n x (fun y => D (S y)) - d/n ≤
        rayAverage n x (fun y => T*angularZ n x y*W (S y)) := tilt_lower hs hT hx hx₀ hfeas hV hH (hd h)
    have hc : Continuous (fun _ : ℝ => -(d/n)+c-1.00001) := continuous_const
    have he (u : ℝ) : leftPrice s n K T d φ (1/exitScale n K x) m u =
        B u + (1/exitScale n K x)*(D u + 1*(-(d/n)+c-1.00001)) := by
      simp only [leftPrice,ite_eq_right h,B,D,A,V,c]
      ring
    change exitScale n K x*zMean n x (fun y => leftPrice s n K T d φ (1/exitScale n K x) m (S y)) ≤ _
    have hDC : Continuous (fun u => D u + 1*(-(d/n)+c-1.00001)) := by fun_prop
    simp only [he]
    rw [mean_affine (hi hB) (hi hDC),mean_affine (hi hD) (hi hc),zMean_const hz,
      mul_add,← mul_assoc (exitScale n K x) (1/exitScale n K x),mul_one_div_cancel hy.ne']
    linarith only [hf,hF,hX,ht]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
