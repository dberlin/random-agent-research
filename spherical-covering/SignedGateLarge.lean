module

public import SignedGate
public import SignedGaussianTable

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGate
open SignedScore SphericalCovering.SignedGate.Bound

/-! The last band has no upper cutoff on K. Its endpoint 400 is used
only for the chord test, not as an upper bound on the parameter. -/
structure Large where
  first : ℕ
  stop : ℕ
  price : ℕ
  loss : ℕ

namespace Large
variable (i : Large)

def c065 : Bound := ⟨0.65,.ratio 65 100,by convert FixedBox.ratio_at 65 100 using 1; norm_num⟩
def c072 : Bound := ⟨0.72,.ratio 72 100,by convert FixedBox.ratio_at 72 100 using 1; norm_num⟩
def c0852 : Bound := ⟨0.852,.ratio 852 1000,by convert FixedBox.ratio_at 852 1000 using 1; norm_num⟩
def c56 : Bound := ⟨5.6,.ratio 56 10,by convert FixedBox.ratio_at 56 10 using 1; norm_num⟩
def c0015 : Bound := ⟨0.0015,.ratio 15 10000,by convert FixedBox.ratio_at 15 10000 using 1; norm_num⟩

def k := whole i.first
def u := whole i.stop
def r : Bound := 1/400
def α := 1-r
def δ := whole i.loss/1000000/400
def R := whole i.price/10000000
def t₂ := (i.k-1).sq/(i.k+1+r)
def β := 1/(2-1/(α.sq*α)*(1+(1+r)/i.k))
def μ := i.β*i.δ
def A := i.t₂/2
def a := 1/((1-2*r)*i.A)
def b := i.k/(i.A*(400-2))
def b₀ := (2*(1+i.A)).root/i.A
def c := (i.b₀+(i.b₀.sq+4*(1+1/c0852.root)/i.A).root)/2
def x := (i.a+(i.b.root+i.c*i.β.root).sq)*i.δ
def γ := if i.first = 100 then (1 : Bound) else (i.u+1-2*i.u*r)/(i.u-1)
def ν := (if i.first < 50 then (1200:Bound) else if i.first = 50 then 1175 else 1155)/1000*i.γ
def ratio := i.ν/i.γ
def m := (c05-r)*i.k+c05
def endpoint := c0795*min (i.ratio*i.m*i.k/(i.k-1)-1) (i.ratio*i.m)-i.k.root
def chord (v : Bound) := 1/(c0795*v)-1/v.sq+r+v*r/c0795
def Z (z : Bound) := (1+16*r/i.t₂)*z/(α.sq*i.γ)+c56*r.sq
def factor := 2*(1+2*r).sq
def M (z : Bound) :=
  let s := 2*z/α.sq
  factor*(1+6/i.t₂+2*s.root/i.t₂+s/i.t₂.sq)
def T := 2*(i.R*(1+i.δ)-(c065-1/2)*i.δ-c072*i.μ.root-(1/2+1/(i.k-1))*i.x)
def V := 2*(i.x.root+(i.x+2*i.T).root).sq+108*i.Z i.μ+4*r*i.T
def base := i.M 0
def err := i.M i.μ-i.base+factor/i.t₂
def mixed := 2*i.T*i.base.root+min (i.V*i.err).root (3*i.err/i.base.root)
def rhs := i.Z i.μ*(i.M i.μ+c1335*i.ν*i.mixed)

def ready : Bool :=
  (0:Bound).lt r && r.lt 1 && (1:Bound).lt i.k && (0:Bound).lt i.γ &&
  (0:Bound).lt i.ν && (0:Bound).lt i.μ && (0:Bound).lt i.x

def passes : Bool :=
  i.ready && i.δ.lt c0015 && i.μ.lt c0015 && i.ν.lt 2 &&
  (1+chord i.t₂.root).lt i.ν && (1+chord i.u.root).lt i.ν &&
  (1/(2*i.k.root)).lt (c0795*i.ratio*(c05-r-1/(i.k-1).sq)) &&
  ((i.ratio+c202*r)/i.t₂.root).lt i.endpoint &&
  (i.M c015+c1335*i.ν*(24*i.M c015).root).lt 36 && (4:Bound).lt (36*i.Z c015) &&
  (1/2+i.R).lt c065 && (0:Bound).lt i.T && i.rhs.lt i.T.sq

def band (h : i.ready) : Band := by
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  exact ⟨r.val,i.k.val,i.γ.val,i.ν.val,i.μ.val,i.x.val,strict h₁,strict h₂,strict h₃,
    strict h₄,(strict h₅).le,(strict h₆).le,(strict h₇).le⟩

structure Pass (h : i.ready) : Prop where
  loss : i.δ.val ≤ 0.0015
  budget : (i.band h).μ ≤ 0.0015
  nu : (i.band h).ν ≤ 2
  left : 1+(chord i.t₂.root).val ≤ (i.band h).ν
  right : 1+(chord i.u.root).val ≤ (i.band h).ν
  slope : let q := i.band h
    1/(2*√q.k) ≤ 0.795*(q.ν/q.γ)*(0.5-q.r-1/(q.k-1)^2)
  price : let q := i.band h
    (q.ν/q.γ+2.02*q.r)/√q.t₂ ≤ SignedNegative.endpoint q.r (q.ν/q.γ) q.k
  small : let q := i.band h
    q.M 0.15+1.335*q.ν*√(24*q.M 0.15) ≤ 36
  large : 4 ≤ 36*(i.band h).Z 16 5.6 0.15
  cost : 1/2+i.R.val ≤ 0.65
  positive : 0 < (i.band h).largeThreshold i.R.val i.δ.val
  gate : let q := i.band h
    let t := q.largeThreshold i.R.val i.δ.val
    q.large.rhs t < t^2

theorem sound (h : i.passes) : ∃ w : i.ready, i.Pass w := by
  simp only [passes,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩,h₁₂⟩ := h
  refine ⟨hw,(strict h₁).le,(strict h₂).le,(strict h₃).le,(strict h₄).le,(strict h₅).le,
    (strict h₆).le,(strict h₇).le,(strict h₈).le,(strict h₉).le,(strict h₁₀).le,strict h₁₁,?_⟩
  simp only [Envelope.rhs,Envelope.charge,Band.large_error]
  exact strict h₁₂

def rows : List Large := [
  ⟨6,7,645251,309773⟩,⟨7,8,645251,318965⟩,⟨8,10,606596,341725⟩,
  ⟨10,12,606596,356177⟩,⟨12,15,606596,377253⟩,⟨15,20,584550,405187⟩,
  ⟨20,30,584550,437974⟩,⟨30,50,579259,474766⟩,⟨50,100,567322,508285⟩,
  ⟨100,400,567322,540239⟩]

theorem checked : rows.all passes = true := by decide +kernel

theorem table (hi : i ∈ rows) : ∃ w : i.ready, i.Pass w :=
  i.sound (List.all_eq_true.mp checked i hi)

theorem price_eq (hi : i ∈ rows) :
    i.R.val = ((SignedGaussianTable.select i.k.val).target:ℝ)/10000000 := by
  have hh : i.price = (SignedGaussianTable.select (i.first:ℝ)).target := by
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;>
      norm_num [SignedGaussianTable.select,SignedGaussianGridA.row6,SignedGaussianGridA.row8,
        SignedGaussianGridA.row15,SignedGaussianGridA.row30,SignedGaussianGridA.row50]
  change (i.price:ℝ)/10000000 = _
  rw [hh]
  rfl

theorem choose {K : ℝ} (hk : 6 ≤ K) :
    ∃ i ∈ rows, i.k.val ≤ K ∧ (K ≤ i.u.val ∨ i.first = 100) ∧
      (K ≤ SignedGaussianTable.upper i.k.val ∨ 50 ≤ i.k.val) := by
  change ∃ i ∈ rows, (i.first:ℝ) ≤ K ∧ (K ≤ (i.stop:ℝ) ∨ i.first = 100) ∧
    (K ≤ SignedGaussianTable.upper i.first ∨ 50 ≤ (i.first:ℝ))
  norm_num [rows,SignedGaussianTable.upper]
  grind

end Large
end SphericalCovering.SignedGate
