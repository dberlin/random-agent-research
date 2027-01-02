module

public import ChartJetBall

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall

structure Weights where
  b : JetBall
  g : JetBall
  w : JetBall

structure Weights.Has (u : Weights) (p : Row) : Prop where
  b : u.b.Has p.b
  g : u.g.Has p.g
  w : u.w.Has p.w

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
