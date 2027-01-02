module

public import ChartHighQuotientBall

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open ChartQuotient ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData

structure Pair where
  num : Model
  den : Model

structure Pair.Fits (a : Pair) (r : Ratio) : Prop where
  num : a.num.Fits r.num
  den : a.den.Fits r.den

structure Cap where
  a : Model
  b : Model
  F : Model
  G : Model
  ref : Model
  alpha : Model
  inv : Model

namespace Cap

structure Fits {n : ℕ} (s : Cap) (d : Input n) : Prop where
  a : s.a.Fits d.a
  b : s.b.Fits d.b
  F : s.F.Fits d.F
  G : s.G.Fits d.G
  ref : s.ref.Fits d.ref
  alpha : s.alpha.Fits (Ball.scalar (((n:ℝ)-1)/n))
  inv : s.inv.Fits (Ball.scalar (1/(n:ℝ)))

variable (s : Cap)

def E := s.F.sub ((s.alpha.mul s.ref).mul s.G)
def D := (s.inv.mul s.G).sub (s.ref.mul s.E)
def rem := s.a.sub (s.ref.mul s.b)
def d := (Model.scalar JetBall.one).sub (s.ref.mul s.ref)

def h : Pair := ⟨s.a,s.b⟩
def H : Pair := ⟨s.F,s.G⟩
def ell : Pair := ⟨s.a.mul s.E,s.b.mul s.F⟩
def gap : Pair := ⟨s.rem,s.b⟩
def mult : Pair := ⟨s.F.mul s.b,s.a.mul s.D⟩
def line : Pair := ⟨s.F.mul s.rem,(s.G.mul s.d).mul s.a⟩
def k₁ : Pair :=
  let den := (s.b.mul s.G).mul s.d
  ⟨(den.mul s.inv).sub (s.F.mul s.rem),den⟩
def k₂ : Pair :=
  let den := s.b.mul s.G
  ⟨(den.mul s.inv).sub (s.a.mul s.E),den⟩

def psi (t : JetBall) : Pair := ⟨Model.scalar JetBall.one,(Model.scalar t).mul s.b⟩
def delta (n : ℕ) (t : JetBall) (K P p₀ : Model) : Pair :=
  let np := (Model.scalar (JetBall.one.times n)).mul p₀
  let diff := ((P.mul (Model.scalar t)).mul s.b).sub np
  ⟨(((diff.mul K).mul s.D).mul s.b).add ((np.mul s.a).mul (s.F.sub (K.mul s.E))),
    ((p₀.mul K).mul s.D).mul s.b⟩

variable {s} {n : ℕ} {x : Input n} (w : s.Fits x)
include w

lemma Fits.E : s.E.Fits x.E₀ := w.F.sub ((w.alpha.mul w.ref).mul w.G)
lemma Fits.D : s.D.Fits x.D₀ := (w.inv.mul w.G).sub (w.ref.mul w.E)
lemma Fits.rem : s.rem.Fits (x.a.sub (x.ref.mul x.b)) := w.a.sub (w.ref.mul w.b)
lemma Fits.d : s.d.Fits ((Ball.scalar 1).sub (x.ref.mul x.ref)) :=
  (Model.scalar_at JetBall.has_one).sub (w.ref.mul w.ref)

lemma Fits.h : s.h.Fits x.h := ⟨w.a,w.b⟩
lemma Fits.H : s.H.Fits x.H := ⟨w.F,w.G⟩
lemma Fits.ell : s.ell.Fits x.ell := ⟨w.a.mul w.E,w.b.mul w.F⟩
lemma Fits.gap : s.gap.Fits x.gap := ⟨w.rem,w.b⟩
lemma Fits.mult : s.mult.Fits x.mult := ⟨w.F.mul w.b,w.a.mul w.D⟩
lemma Fits.line : s.line.Fits x.line := ⟨w.F.mul w.rem,(w.G.mul w.d).mul w.a⟩
lemma Fits.k₁ : s.k₁.Fits x.k₁ := by
  have t := (w.b.mul w.G).mul w.d
  exact ⟨(t.mul w.inv).sub (w.F.mul w.rem),t⟩
lemma Fits.k₂ : s.k₂.Fits x.k₂ := by
  have t := w.b.mul w.G
  exact ⟨(t.mul w.inv).sub (w.a.mul w.E),t⟩

lemma Fits.psi {t : JetBall} (ht : t.Has (ChartSeries.T n x.c)) : (s.psi t).Fits x.psi :=
  ⟨Model.scalar_at JetBall.has_one,(Model.scalar_at ht).mul w.b⟩

lemma Fits.delta {t : JetBall} {K P p₀ : Model} (ht : t.Has (ChartSeries.T n x.c))
    (hk : K.Fits x.K) (hp : P.Fits (x.price.row true)) (hq : p₀.Fits (x.price.row false)) :
    (s.delta n t K P p₀).Fits x.delta := by
  have hn : (JetBall.one.times n).Has n := by simpa using JetBall.has_one.times n
  have np := (Model.scalar_at hn).mul hq
  have diff := ((hp.mul (Model.scalar_at ht)).mul w.b).sub np
  exact ⟨(((diff.mul hk).mul w.D).mul w.b).add ((np.mul w.a).mul (w.F.sub (hk.mul w.E))),
    ((hq.mul hk).mul w.D).mul w.b⟩

end Cap

end SphericalCovering.ChartHighQuotient
