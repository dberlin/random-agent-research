module

public import ChartEarlyWideAnchor
public import ChartHighAnchorModel

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Moments.Mass.Taylor.Grid ChartEarly.Concentration.Jet
open ChartQuotient ChartHighQuotient Set

/-! Bound the whole price curve by a polynomial with nonnegative
coefficients in `K-6`. Only one Taylor panel and one residual are used.
Convexity then reduces every reference budget to its two endpoints. -/

def coefficients : List ℚ :=
  [17515458/10000,10902485/10000,34855657/100000,7683952/100000,
   131622/10000,186991/100000,229432/1000000,24997/1000000]

def value (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c+x*value x cs

def width : ℚ := 43/1000
def place := 40*middle-5
def span := 40*radius 365 middle*width

def series (j : Bool) := ChartHighAnchor.evaluate (JetBall.column 365 74 middle (starts j) 41) width 74

def model : List ℚ → Model
  | [] => Model.scalar JetBall.zero
  | c :: cs => (Model.scalar (rat c)).add ((Model.affine (rat place) (rat span)).mul (model cs))

def residual := ((model coefficients).mul (series false)).sub (series true)

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem checked : le JetBall.zero residual.lower = true := by decide +kernel

theorem covers : 0 < span ∧ place-span ≤ 1/400 ∧ 1/4 ≤ place+span := by decide +kernel

noncomputable section
variable {x y a b z K : ℝ} {cs : List ℚ}

def poly (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => c+x*poly x cs

def ball : List ℚ → Ball
  | [] => Ball.scalar 0
  | c :: cs => (Ball.scalar c).add ((Ball.affine place span).mul (ball cs))

lemma at_rat (t : ℚ) : poly t cs = value t cs := by
  induction cs with
  | nil => simp [poly,value]
  | cons c cs ih => rw [poly,value,Rat.cast_add,Rat.cast_mul,ih]

private lemma fits (cs : List ℚ) : (model cs).Fits (ball cs) := by
  induction cs with
  | nil => exact Model.scalar_at JetBall.has_zero
  | cons c cs ih =>
    exact (Model.scalar_at (rat_at c)).add ((Model.affine_at (rat_at place) (rat_at span)).mul ih)

private lemma has (hz : |z| ≤ 1) (cs : List ℚ) :
    (ball cs).Has z (poly ((place:ℝ)+span*z) cs) := by
  induction cs with
  | nil => exact Ball.scalar_has _ _
  | cons c cs ih => exact (Ball.scalar_has _ _).add ((Ball.affine_has _ _ _).mul ih hz)

private lemma row (hz : |z| ≤ 1) (j : Bool) :
    ∃ d : Ball, (series j).Fits d ∧ d.Has z (X 41 j (region.c+region.r*((width:ℝ)*z))) := by
  have hc := stage20
  have ht : |(width:ℝ)| < 1 := by norm_num [width]
  have hx : |(width:ℝ)*z| < 1 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  have hh := hc.sound (show Active 45 41 from ⟨by decide,by decide⟩) hx j
  refine ⟨_,ChartHighAnchor.evaluate_fits _ _ _,?_⟩
  exact rowBall_has (d := region.d j 41) (div_nonneg (Nat.cast_nonneg _) JetBall.pos.le) ht hz hh

/-- Uniform analytic price cap, before the reference is chosen. -/
theorem price (hk : K ∈ Icc (2401/400:ℝ) (25/4)) : regularPrice 41 K ≤ poly (K-6) coefficients := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr covers.1
  have hl := Rat.cast_le (K := ℝ) |>.mpr covers.2.1
  have hu := Rat.cast_le (K := ℝ) |>.mpr covers.2.2
  push_cast at hl hu
  let z := (K-6-place)/span
  have hz : |z| ≤ 1 := by
    unfold z; rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hk.1,hk.2,hl,hu]
  let t := region.c+region.r*((width:ℝ)*z)
  have hx : K-6 = (place:ℝ)+span*z := by unfold z; rw [mul_div_cancel₀ _ hp.ne']; ring
  have hb : Mass.B 41 t = K := by
    simp only [t,region,JetBall.panel,Mass.B,Nat.cast_ofNat]
    unfold place span at hx
    push_cast at hx; linarith only [hx]
  have ht : t ∈ Ioo (0:ℝ) 1 := by
    norm_num [Mass.B] at hb; constructor <;> linarith only [hb,hk.1,hk.2]
  obtain ⟨A,hA,ha⟩ := row hz false
  obtain ⟨C,hC,hc⟩ := row hz true
  have h := ((has hz coefficients).mul ha hz).sub hc
  have e := le_at JetBall.has_zero (((fits coefficients).mul hA).sub hC).lower checked
  have hs := e.trans (h.bounds hz (show z = (-1+1)/2+(1- -1)/2*z by ring)).1
  obtain ⟨hpos,he⟩ := Sharp.ratio (by decide : 1 < 41) ht
  rw [hb] at he
  rw [← he,Sharp.price,div_le_iff₀ hpos,hx]
  exact sub_nonneg.mp hs

private lemma convex (h : ∀ c ∈ cs, 0 ≤ c) (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    0 ≤ poly x cs ∧ poly x cs ≤ poly y cs ∧
    poly (a*x+b*y) cs ≤ a*poly x cs+b*poly y cs := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    obtain ⟨hp,hm,hc⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hy' := hx.trans hy
    have hq : 0 ≤ (c:ℝ) := Rat.cast_nonneg.mpr (h _ List.mem_cons_self)
    simp only [poly]
    refine ⟨by positivity,add_le_add le_rfl (mul_le_mul hy hm hp hy'),?_⟩
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ a*x+b*y)))
    have he := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hm))
    linarith only [he,congrArg (fun t => t*(a*(x*poly x cs)+b*(y*poly y cs))) hab,
      congrArg (fun t => t*(c:ℝ)) hab]

lemma interpolate (hx : 6 ≤ x) (hy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    poly (a*x+b*y-6) coefficients ≤ a*poly (x-6) coefficients+b*poly (y-6) coefficients := by
  have h : ∀ c ∈ coefficients, 0 ≤ c := by decide +kernel
  rw [show a*x+b*y-6 = a*(x-6)+b*(y-6) by linarith only [hab]]
  exact (convex h (sub_nonneg.mpr hx) (sub_le_sub_right hy 6) ha hb hab).2.2

end
end SphericalCovering.ChartEarly.Wide
