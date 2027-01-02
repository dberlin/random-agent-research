module

public import ChartHighTemplateCap

@[expose] public section
namespace SphericalCovering.ChartHighTemplate
open ChartHighQuotient ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData ChartQuotient ChartFixed

/-- Centres are untrusted suggestions from the constant coefficients. The
residual check uses the original tapes, including all coefficient radii. -/
def centre (a b : Model) : ℚ :=
  ((a.poly.headD JetBall.zero).mid:ℚ) / (b.poly.headD JetBall.zero).mid

def direct (p : Pair) (B : FixedBox) := p.check (centre p.num p.den) (low B) (high B)

def quarterTest (p : Pair) (k : ℤ) (l u : ℚ) :=
  p.localTest k (centre (p.num.translate k) (p.den.translate k)) l u

def quarters (p : Pair) (l u : ℚ) :=
  quarterTest p (-3) l u && quarterTest p (-1) l u && quarterTest p 1 l u && quarterTest p 3 l u

variable {p : Pair} {R : Ratio} {B : FixedBox} {I : Enclosure} {l u : ℚ}

theorem direct_sound (h : p.Fits R) (e : direct p B = true) : R.Checks (box B) (-1) 1 :=
  h.checks _ _ _ (Card.low_cast _) (Card.high_cast _) e

theorem quarters_sound (h : p.Fits R) (hl : (l:ℝ) = I.lo) (hu : (u:ℝ) = I.hi)
    (e : quarters p l u = true) : R.Checks I (-1) 1 := by
  simp only [quarters,quarterTest,Bool.and_eq_true] at e
  refine .split (t := 0) (by norm_num) (.split (t := -1/2) (by norm_num) ?_ ?_)
    (.split (t := 1/2) (by norm_num) ?_ ?_)
  · exact h.localChecks (-3) _ l u hl hu (by norm_num) (by norm_num) e.1.1.1
  · exact h.localChecks (-1) _ l u hl hu (by norm_num) (by norm_num) e.1.1.2
  · exact h.localChecks 1 _ l u hl hu (by norm_num) (by norm_num) e.1.2
  · exact h.localChecks 3 _ l u hl hu (by norm_num) (by norm_num) e.2

namespace Card
variable (s : Card)

def capOK :=
  let c := s.cap
  let f := s.frame
  direct c.h f.h && direct c.H f.ref.H && direct c.ell f.ell && direct c.gap f.gap &&
    direct c.mult f.mult && direct c.line f.ref.line && direct c.k₁ f.ref.k₁ && direct c.k₂ f.ref.k₂

def psiPair := s.cap.psi s.massRatio

def psiMax := 16*centre s.psiPair.num s.psiPair.den

noncomputable def psi : Enclosure := ⟨((-s.psiMax:ℚ):ℝ),s.psiMax⟩

def psiOK := s.psiPair.check (centre s.psiPair.num s.psiPair.den) (-s.psiMax) s.psiMax

def deltaOK (P Q : Model) := quarters (s.cap.delta s.n s.massRatio s.K P Q) (-100) s.Δ

variable {s} {order : ℕ} {path : JetBall.PricePath s.n order s.center} {P Q : Model}

theorem quotients {a : s.affine = true} (hc : s.site = true) (ht : s.massOK = true)
    (hf : s.capOK = true) (hp : s.psiOK = true)
    (hx : P.Fits ((data a path).input.price.row true))
    (hy : Q.Fits ((data a path).input.price.row false)) (hd : s.deltaOK P Q = true) :
    (data a path).input.Quotients (s.hull s.psi) := by
  have f := cap_fits a path hc
  have t := mass_has a path hc ht
  simp only [capOK,Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨h,H⟩,e⟩,g⟩,m⟩,l⟩,k⟩,j⟩ := hf
  exact ⟨direct_sound f.h h,direct_sound f.H H,direct_sound f.ell e,direct_sound f.gap g,
    direct_sound f.mult m,direct_sound f.line l,direct_sound f.k₁ k,direct_sound f.k₂ j,
    (f.psi t).checks _ _ _ rfl rfl hp,
    quarters_sound (f.delta t (K_fits a path) hx hy) (by norm_num [hull]) rfl hd⟩

end Card
end SphericalCovering.ChartHighTemplate
