module

public import ChartHighTemplate
public import ChartHighQuotientLocal
public import ChartEarlyConcentration

@[expose] public section
namespace SphericalCovering.ChartHighTemplate.Card
open ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor ChartHighQuotient ChartQuotient
open ChartConcentration ChartFixed Real

variable (s : Card)

def site := ChartFixed.valid s.n s.c.den s.c.num

def axis (m : ℕ) := mean m s.c.den s.c.num

def cap : Cap :=
  let a := lift (s.axis (s.n-1))
  let b := lift (s.axis s.n)
  ⟨numerator (s.n-1) s.c s.v a,denominator (s.n-1) s.c s.v a,
   numerator s.n s.c s.v b,denominator s.n s.c s.v b,Model.affine (rat s.c) (rat s.v),
   Model.scalar (rat (((s.n:ℚ)-1)/s.n)),Model.scalar (rat (1/(s.n:ℚ)))⟩

def scale := (mean (s.n-1) 1 0).div ((FixedBox.nat 2).mul (s.axis (s.n-1)))

def base := root (ofGrid s.c.den s.c.num)

/-- Only the bounded ratio of the two means is evaluated on the coarse grid.
Raise the square root on the large grid to preserve the relative accuracy
of small cap masses. This works in both parities. -/
def massRatio := (ChartHighQuotient.pow (lift s.base) (s.n-1)).mul (lift s.scale)

def massOK : Bool := ChartFixed.valid s.n 1 0 && s.base.ok && s.scale.ok

def K := Model.affine (rat s.mid) (rat s.width)

variable {s} {order : ℕ} (a : s.affine = true) (path : JetBall.PricePath s.n order s.center)

lemma means (h : s.site = true) :
    (box (s.axis (s.n-1))).Contains (exitH (s.n-1) s.c) ∧
    (box (s.axis s.n)).Contains (exitH s.n s.c) := by
  have hi := (ChartFixed.site h).1.inside
  rw [Rat.cast_def]
  exact ⟨(pair h).1.mean hi,(pair h).2.mean hi⟩

theorem cap_fits (h : s.site = true) : s.cap.Fits (data a path).input := by
  have hx := lift_at (means h).1
  have hy := lift_at (means h).2
  constructor
  · exact numerator_at s.v hx
  · exact denominator_at s.v hx
  · exact numerator_at s.v hy
  · exact denominator_at s.v hy
  · exact Model.affine_at (rat_at s.c) (rat_at s.v)
  · have h₁ := rat_at (((s.n:ℚ)-1)/s.n)
    push_cast at h₁
    exact Model.scalar_at h₁
  · have h₁ := rat_at (1/(s.n:ℚ))
    push_cast at h₁
    exact Model.scalar_at h₁

theorem K_fits : s.K.Fits (data a path).input.K := by
  have e := Model.affine_at (rat_at s.mid) (rat_at s.width)
  unfold mid width at e
  push_cast at e
  exact e

include a path in
theorem mass_has (h : s.site = true) (w : s.massOK = true) : s.massRatio.Has (ChartSeries.T s.n s.c) := by
  simp only [massOK,Bool.and_eq_true] at w
  obtain ⟨⟨hz,hr⟩,hq⟩ := w
  have hd := (data a path).cap
  have hin : (s.c:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
    have hl : 0 < (s.c:ℝ)-|(s.v:ℝ)| := hd.left
    have hu : (s.c:ℝ)+|(s.v:ℝ)| < 3/4 := hd.right
    constructor <;> linarith [abs_nonneg (s.v:ℝ)]
  have hh : (s.axis (s.n-1)).Contains (exitH (s.n-1) s.c) := fun _ => (means h).1
  have h₀ : (mean (s.n-1) 1 0).Contains (exitH (s.n-1) 0) := by
    intro _
    have e := (pair hz).1.mean (ChartFixed.site hz).1.inside
    norm_num only [Int.cast_zero,zero_div] at e
    exact e
  have hc : (ofGrid s.c.den s.c.num).Contains (s.c:ℝ) := by
    rw [Rat.cast_def]; exact grid_at _ _
  have hb := lift_at ((ChartFixed.one.sub hc.sq).sqrt hr)
  have hs := lift_at (h₀.div (ChartFixed.two.mul hh) hq)
  rw [show ChartSeries.T s.n s.c = (exitPsi s.n s.c)⁻¹ by rw [ChartSeries.T,exitPsi,inv_div],
    ChartEarly.Concentration.psi_inv hd.dim hin,mul_div_assoc]
  exact (ChartHighQuotient.pow_at hb (s.n-1)).mul hs

end SphericalCovering.ChartHighTemplate.Card
