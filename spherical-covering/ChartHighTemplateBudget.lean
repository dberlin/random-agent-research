module

public import ChartHighTree
public import ChartPartition

@[expose] public section
namespace SphericalCovering.ChartHighTemplate
open ChartGaussian.TestData ChartQuotient.Input ChartHighTree ChartBudget ChartFixed

/-- Common input to the geometric mesh, the quotient certificates, and
all regular-moment leaves. Only the transverse-price interval is not
needed in the budget tests. -/
structure Card where
  n : ℕ
  center : ℚ
  half : ℚ
  c : ℚ
  v : ℚ
  U : ℚ
  δ : ℚ
  frame : Frame
  start : ℤ
  mass : FixedBox
  Δ : ℚ
  b : ℚ
  B : ℚ
  e : ℚ
  η : ℚ
  lossRoot : ℚ
  dimRoot : ℚ

/-- Proposed rational bounds for the graph charges. -/
structure Costs where
  first : ℚ
  second : ℚ
  third : ℚ
  fourth : ℚ
  fifth : ℚ
  sixth : ℚ
  op : ℚ
  kappa : ℚ

noncomputable def Costs.real (q : Costs) : ChartRadiusBox.Box :=
  ⟨q.first,q.second,q.third,q.fourth,q.fifth,q.sixth⟩

def low (x : FixedBox) : ℚ := x.lo/(FixedBox.S:ℚ)
def high (x : FixedBox) : ℚ := x.hi/(FixedBox.S:ℚ)

namespace Card
variable (s : Card)

def mid : ℚ := 1+((s.n:ℚ)-1)*s.center
def width : ℚ := ((s.n:ℚ)-1)*s.half
def left := s.mid-|s.width|
def right := s.mid+|s.width|

noncomputable def hull (psi : Enclosure) : Hull :=
  let f := s.frame
  ⟨box f.h,box f.ref.H,box f.ell,box f.gap,box f.mult,box f.ref.line,
    box f.ref.k₁,box f.ref.k₂,psi,⟨-100,s.Δ⟩⟩

noncomputable def budget : Budget := ⟨s.Δ,s.b,s.B,s.e,s.η⟩

def curvature := low s.frame.mult * low s.frame.h ^ 2 * s.b

def contract (v : ℚ) := min v (s.Δ/(4*s.curvature*(1-v)))

def charge := s.Δ/(1-s.contract (s.contract s.η))

def affordable : Bool :=
  let f := s.frame
  decide (3 < s.n ∧ 0 ≤ s.Δ ∧ 0 < low f.h ∧ 0 < low f.ref.H ∧ 0 < low f.mult ∧
    0 < low f.gap ∧ 0 < s.b ∧ 0 ≤ s.B ∧
    s.b*(high f.ref.H*high f.gap) ≤ low f.ref.k₂ ∧
    high f.ref.k₂ ≤ s.B*(low f.ref.H*low f.gap) ∧
    high f.mult*(((s.n:ℚ)+1)/s.n^2) ≤ 2*low f.h*(1/high f.gap) ∧
    0 ≤ s.η*low f.h ∧ s.Δ/(low f.mult*s.b) ≤ (s.η*low f.h)^2 ∧
    s.η < 1 ∧ s.charge/s.curvature+s.η ≤ 1 ∧ 0 ≤ s.e ∧ s.B*s.Δ/low f.mult ≤ s.e^2 ∧
    low s.mass ≤ s.charge ∧ s.charge ≤ high s.mass)

def drift : Bool :=
  decide (0 < low s.frame.ell ∧ 0 ≤ s.lossRoot ∧ s.Δ/low s.frame.mult ≤ s.lossRoot^2 ∧
    0 ≤ s.dimRoot ∧ (s.n:ℚ) ≤ s.dimRoot^2 ∧
    ((s.lossRoot+s.dimRoot*s.e)/((s.n:ℚ)*low s.frame.ell))^2 ≤ s.δ)

noncomputable section
open Real

lemma low_cast (x : FixedBox) : (low x:ℝ) = (box x).lo := by unfold low box; push_cast; rfl
lemma high_cast (x : FixedBox) : (high x:ℝ) = (box x).hi := by unfold high box; push_cast; rfl

variable {s} (psi : Enclosure)

theorem pass (h : s.affordable = true) :
    s.budget.Pass s.n (s.hull psi) ∧ s.mass.Contains (s.budget.mass (s.hull psi)) := by
  simp only [affordable,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at h
  unfold charge contract curvature at h
  push_cast at h
  simp only [low_cast,high_cast] at h
  obtain ⟨hn,hd,hh,hH,hm,hg,hb,hB,h₁,h₂,h₃,ha,ha',hη,hcost,he,herr,hlo,hhi⟩ := h
  exact ⟨⟨hn,le_rfl,hd,hh,hH,hm,hg,hb,hB,h₁,h₂,h₃,
    (div_le_iff₀ hh).mpr (Real.sqrt_le_iff.mpr ⟨ha,ha'⟩),hη,hcost,he,herr⟩,
    fun _ => ⟨hlo,hhi⟩⟩

theorem loss (h : s.affordable = true) (d : s.drift = true) :
    0 < (s.hull psi).ell.lo ∧ ChartShared.shift s.n s.budget (s.hull psi) ≤ s.δ := by
  simp only [drift,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at d
  push_cast at d
  simp only [low_cast] at d
  obtain ⟨hl,h₁,h₂,h₃,h₄,h₅⟩ := d
  have he : 0 ≤ (s.e:ℝ) := (pass psi h).1.positive
  refine ⟨hl,(pow_le_pow_left₀ ?_
    (div_le_div_of_nonneg_right (add_le_add (Real.sqrt_le_iff.mpr ⟨h₁,h₂⟩)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨h₃,h₄⟩) he))
      (mul_nonneg (Nat.cast_nonneg _) hl.le)) 2).trans h₅⟩
  positivity

end
end Card
end SphericalCovering.ChartHighTemplate
