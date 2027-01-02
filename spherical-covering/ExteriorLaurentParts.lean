module

public import ExteriorLaurentOutput

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent

/-- The three channels may be checked in separate kernel invocations. The
mode count and all seven thresholds are those of the original joint test. -/
structure ChannelsOut (a w : ℕ) where
  f : Modes a w
  j : Modes a w
  b : Modes a w

variable {a w : ℕ}

def parts (s : Strip) (u : Input a w) : ChannelsOut a w :=
  let t := Output.contract s u (degree s + 1)
  ⟨subSeries (subSeries (scale (L s) u.G.p) t.hp) (Output.guided s u.M.p),
    subSeries (subSeries (subSeries (scale (L s) u.G.q) t.hq) (scale (rParam s) t.cq))
      (Output.guided s u.M.q), subSeries (scale (rParam s) t.cy) t.bp⟩

namespace ChannelsOut

def cost (p : ChannelsOut a w) (l : Modes a w) :=
  measure (charges l) (max p.f.length (max p.j.length p.b.length))

def zero : Budget := ⟨0,0,0⟩

def testF (p : ChannelsOut a w) (s : Strip) := half s (p.cost p.f) zero zero
def testJ (p : ChannelsOut a w) (s : Strip) := half s zero (p.cost p.j) zero
def testB (p : ChannelsOut a w) (s : Strip) := half s zero zero (p.cost p.b)

private theorem join (s : Strip) (f j b : Budget) (hf : half s f zero zero)
    (hj : half s zero j zero) (hb : half s zero zero b) : half s f j b := by
  cases s <;> simp only [half,Bool.and_eq_true] at hf hj hb ⊢ <;> tauto

theorem output_of_parts {s : Strip} {u : Input a w}
    (hf : (parts s u).testF s) (hj : (parts s u).testJ s) (hb : (parts s u).testB s) :
    output s u :=
  join s _ _ _ hf hj hb

end ChannelsOut
end SphericalCovering.AngularLoss.Exterior.C16.Laurent
