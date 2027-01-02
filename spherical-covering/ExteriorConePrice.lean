module

public import ExteriorCertified

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory ConeTransfer Slope Diagonal

variable {s : Strip} {n k : ℕ} {K c T x : ℝ}

/-- The constant shift of C and the exit slope multiply the same retained moment.
The shift of H also sees the first column moment. -/
def priceNumerator (n : ℕ) (K L T F g : ℝ) (k : ℕ) (H C : ℕ → ℝ) (h d x : ℝ) :=
  numerator n K L T F k H C x -
    h*(T*angularN n x - (1-1/(n:ℝ))*√K*moment n x 1 1) -
    (d+g)*rayV n K T x*angularN n x

/-- Off-axis price of two shifted polynomials, with no diagonal hypotheses on F or g. -/
theorem cost_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : x ∈ SignedTangent.band n)
    (φ : Fields) (H C : ℕ → ℝ) (h d : ℝ)
    (hH : φ.H = fun u => value k H u + h) (hC : φ.C = fun u => value k C u + d) :
    angularM n x * φ.cost n K c T x =
      priceNumerator n K (c*(2*angularM n 0)) T (φ.F T) (φ.g T) k H C h d x := by
  have hm := (mass_pos_ray hn hx).ne'
  let r := rayV n K T x
  have hr : √K*x-n*regularA n K*T = r := by
    unfold r rayV
    rw [mul_sub,← mul_assoc (√K) _ T,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  let U (y : ℝ) := (rayS n K T x y - rayY n K x y)*value k H (rayS n K T x y)
  let W (y : ℝ) := angularZ n x y*value k C (rayS n K T x y)
  let A := h*T + (d+φ.g T)*r
  let B := h*(1-1/(n:ℝ))*√K
  let w := angularKernel n x
  let Z := angularZ n x
  have hu : IntegrableOn (fun y => U y*w y) (Set.Ioi 0) := by
    have := value_continuous k H
    simpa only [U,w,rayY,rayS,mul_assoc] using Diagonal.integrable hn hx
      (f := fun z => (T*z.1+√K*z.2/n-√K*z.2)*value k H (T*z.1+√K*z.2/n)) (by fun_prop)
  have hw : IntegrableOn (fun y => W y*w y) (Set.Ioi 0) := by
    have := value_continuous k C
    simpa only [W,w,rayY,rayS,mul_assoc] using Diagonal.integrable hn hx
      (f := fun z => z.1*value k C (T*z.1+√K*z.2/n)) (by fun_prop)
  have hi : IntegrableOn w (Set.Ioi 0) := by
    by_contra he
    exact hm (integral_undef he)
  have hz : IntegrableOn (fun y => Z y*w y) (Set.Ioi 0) :=
    Diagonal.integrable hn hx continuous_fst
  have hy : IntegrableOn (fun y => y*Z y*w y) (Set.Ioi 0) :=
    Diagonal.integrable hn hx continuous_snd
  have he (y : ℝ) :
      ((rayS n K T x y-rayY n K x y)*(value k H (rayS n K T x y)+h) +
        r*Z y*(value k C (rayS n K T x y)+d) + (φ.F T+φ.g T*(r*Z y)))*w y =
      U y*w y + r*(W y*w y) + (φ.F T*w y + (A*(Z y*w y) - B*(y*Z y*w y))) := by
    unfold U W A B Z rayS rayY
    ring
  rw [priceNumerator,← raw_exact hn hx,raw,hr,Fields.cost,hH,hC,diagonalCorrection,
    mul_sub,mul_sub (angularM n x) _ (φ.F T),mul_sub (angularM n x) _ (r*_),
    mul_sub (angularM n x) (tangentValue n c x),mul_left_comm (angularM n x) r]
  simp only [rayAverage,mul_div_cancel₀ _ hm]
  have huv : IntegrableOn (fun y => U y*w y + r*(W y*w y)) (Set.Ioi 0) :=
    hu.add (hw.const_mul r)
  have hab : IntegrableOn (fun y => A*(Z y*w y) - B*(y*Z y*w y)) (Set.Ioi 0) :=
    (hz.const_mul A).sub (hy.const_mul B)
  have hf : IntegrableOn (fun y => φ.F T*w y + (A*(Z y*w y) - B*(y*Z y*w y))) (Set.Ioi 0) :=
    (hi.const_mul (φ.F T)).add hab
  rw [funext he,integral_add huv hf,integral_add hu (hw.const_mul r),
    integral_add (hi.const_mul (φ.F T)) hab,integral_sub (hz.const_mul A) (hy.const_mul B)]
  simp only [integral_const_mul,U,W,A,B,Z,w,r,angularN,angularM,moment,pow_one]
  ring

/-- The numerator for exactly the corrected field in `C16.Cones`. -/
def price (hs : s.Covers n K) (t T x : ℝ) :=
  let p := (profile hs).complete hs
  let c := centerPrice s n K
  let z := reference n K t
  let φ := corrected hs p c z
  priceNumerator n K (L s n K) T (φ.F T) (φ.g T) (degree s) (H s n K) (C s n K)
    (p.hShift n K c z) (p.cShift n K c z) x

theorem price_exact (hs : s.Covers n K) (t T : ℝ) (hx : x ∈ SignedTangent.band n) :
    let c := centerPrice s n K
    let φ := corrected hs ((profile hs).complete hs) c (reference n K t)
    angularM n x * φ.cost n K c T x = price hs t T x := by
  intro c φ
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hc : c*(2*angularM n 0) = L s n K :=
    div_mul_cancel₀ _ (mul_pos two_pos (angularM_zero_pos hn')).ne'
  let p := (profile hs).complete hs
  let z := reference n K t
  rw [cost_exact (k := degree s) hn (zero_lt_one.trans hs.2.1) hx φ (H s n K) (C s n K)
    (p.hShift n K c z) (p.cShift n K c z) rfl rfl,hc]
  rfl

end SphericalCovering.AngularLoss.Exterior.C16.Cone
