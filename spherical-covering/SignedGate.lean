module

public import SignedGaussianFinite
public import SignedNegative
public import FixedBox

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGate
open Real SignedScore SignedGaussianFinite

/-! The real expressions and their arithmetic checks are built together.
Only the integer projection is reduced by the kernel on a concrete row. -/
structure Bound where
  val : ℝ
  box : FixedBox
  mem : box.Contains val

namespace Bound

def whole (i : ℕ) : Bound := ⟨i,.nat i,FixedBox.nat_at i⟩
instance (n : ℕ) [n.AtLeastTwo] : OfNat Bound n :=
  ⟨⟨OfNat.ofNat n,.nat n,by rw [← Nat.cast_ofNat]; exact FixedBox.nat_at n⟩⟩
instance : Zero Bound := ⟨⟨0,.nat 0,by simpa using FixedBox.nat_at 0⟩⟩
instance : One Bound := ⟨⟨1,.nat 1,by simpa using FixedBox.nat_at 1⟩⟩
instance : Add Bound := ⟨fun x y => ⟨x.val+y.val,x.box.add y.box,x.mem.add y.mem⟩⟩
instance : Sub Bound := ⟨fun x y => ⟨x.val-y.val,x.box.sub y.box,x.mem.sub y.mem⟩⟩
instance : Mul Bound := ⟨fun x y => ⟨x.val*y.val,x.box.mul y.box,x.mem.mul y.mem⟩⟩
instance : Div Bound := ⟨fun x y => ⟨x.val/y.val,x.box.div y.box,x.mem.div y.mem⟩⟩
instance : Min Bound := ⟨fun x y => ⟨min x.val y.val,x.box.min y.box,x.mem.min y.mem⟩⟩
instance : Max Bound := ⟨fun x y => ⟨max x.val y.val,x.box.max y.box,x.mem.max y.mem⟩⟩
def sq (x : Bound) : Bound := ⟨x.val^2,x.box.sq,x.mem.sq⟩
def root (x : Bound) : Bound := ⟨√x.val,x.box.sqrt,x.mem.sqrt⟩

def lt (x y : Bound) : Bool := x.box.ok && y.box.ok && decide (x.box.hi < y.box.lo)

theorem strict {x y : Bound} (h : x.lt y) : x.val < y.val := by
  simp only [lt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact lt_of_le_of_lt (x.mem h.1.1).2 ((div_lt_div_of_pos_right
    (by exact_mod_cast h.2) (by norm_num [FixedBox.S])).trans_le (y.mem h.1.2).1)

end Bound

open SphericalCovering.SignedGate.Bound

def c015 : Bound := ⟨0.15,.ratio 15 100,by convert FixedBox.ratio_at 15 100 using 1; norm_num⟩
def c05 : Bound := ⟨0.5,.ratio 1 2,by convert FixedBox.ratio_at 1 2 using 1; norm_num⟩
def c0795 : Bound := ⟨0.795,.ratio 795 1000,by convert FixedBox.ratio_at 795 1000 using 1; norm_num⟩
def c105 : Bound := ⟨1.05,.ratio 105 100,by convert FixedBox.ratio_at 105 100 using 1; norm_num⟩
def c116 : Bound := ⟨1.16,.ratio 116 100,by convert FixedBox.ratio_at 116 100 using 1; norm_num⟩
def c1335 : Bound := ⟨1.335,.ratio 1335 1000,by convert FixedBox.ratio_at 1335 1000 using 1; norm_num⟩
def c202 : Bound := ⟨2.02,.ratio 202 100,by convert FixedBox.ratio_at 202 100 using 1; norm_num⟩
def c23 : Bound := ⟨2.3,.ratio 23 10,by convert FixedBox.ratio_at 23 10 using 1; norm_num⟩

structure Input where
  b : Box
  /-- Rounded up in millionths, before dividing by the lower dimension. -/
  loss : ℕ

namespace Input
variable (i : Input)

def k := whole i.b.first/4
def u := whole i.b.stop/4
def N := whole i.b.N
def r := 1/i.N
def δ := whole i.loss/1000000/i.N
def R := (whole i.b.price+4)/10000000
def prob := whole i.b.grid.band.prob/100
def a := whole i.b.grid.band.charge/1000
def P := (1-i.prob+i.a)/(1+i.a)
def α := 1-i.r
def t₂ := (i.k-1).sq/(i.k+1+i.r)
def t := i.t₂.root
def H := i.α.sq*i.k/(i.k+1+i.r)
def β := 1/(2-1/(i.α*i.H))
def μ := i.β*i.δ
def A := i.k/2
def b₀ := (2*(1+i.A)).root/i.A
def c := (i.b₀+(i.b₀.sq+4*(1+1/i.H.root)/i.A).root)/2
def x := max (1/((1-2*i.r)*i.A)+21*i.k/(i.A*(i.N-2))) (c105*i.c.sq*i.β)*i.δ
def γ := (i.u+1-2*i.u*i.r)/(i.u-1)
def ν := max (1+1/(c0795*i.t)-1/i.t₂+i.r+i.u.root*i.r/c0795) (i.γ*c116)
def ratio := i.ν/i.γ
def m := (c05-i.r)*i.k+c05
def endpoint := c0795*min (i.ratio*i.m*i.k/(i.k-1)-1) (i.ratio*i.m)-i.k.root
def Z (z : Bound) := (1+11*i.r/i.t₂)*z/(i.α.sq*i.γ)+c23*i.r.sq
def factor := 2*(1+2*i.r).sq
def M (z : Bound) :=
  let s := 2*z/i.α.sq
  i.factor*(1+6/i.t₂+2*s.root/i.t₂+s/i.t₂.sq)
def miss := (i.μ+(i.μ.sq+8*i.μ*(1+i.δ/2)).root)/4
def T := 2*(i.R*(1+i.δ)-(i.P-1/2)*i.δ-i.miss-(1/2+1/(i.k-1))*i.x)
def V := 2*(i.x.root+(i.x+2*i.T).root).sq+108*i.Z i.μ+4*i.r*i.T
def base := i.M 0+i.factor/i.t₂
def offset := i.M i.μ-i.M 0+i.factor*((i.u-1)/(1/i.r-1)+i.x+i.x.root)/i.t₂
def err := i.offset+i.factor/(2*i.t₂)*i.T
def mixed := 2*i.T*i.base.root+min (i.V*i.err).root (3*i.err/i.base.root)
def rhs := i.Z i.μ*(i.M i.μ+c1335*i.ν*i.mixed)

def ready : Bool :=
  (0:Bound).lt i.r && i.r.lt 1 && (1:Bound).lt i.k && (1:Bound).lt i.u &&
  (1:Bound).lt i.γ && (0:Bound).lt i.ν && (0:Bound).lt i.μ && (0:Bound).lt i.x

def passes : Bool :=
  i.ready &&
  i.ν.lt 2 && (1/(2*i.k.root)).lt (c0795*i.ratio*(c05-i.r-1/(i.k-1).sq)) &&
  ((i.ratio+c202*i.r)/i.t).lt i.endpoint &&
  (i.M c015+c1335*i.ν*(24*i.M c015).root).lt 36 && (4:Bound).lt (36*i.Z c015) &&
  (1/2+i.R).lt i.P && (0:Bound).lt i.T && i.rhs.lt i.T.sq

structure Ready : Prop where
  hr : 0 < i.r.val
  hr' : i.r.val < 1
  hk : 1 < i.k.val
  hu : 1 < i.u.val
  hγ : 1 < i.γ.val
  hν : 0 < i.ν.val
  hμ : 0 < i.μ.val
  hx : 0 < i.x.val

theorem ready_sound (h : i.ready) : i.Ready := by
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := h
  exact ⟨strict h₁,strict h₂,strict h₃,strict h₄,strict h₅,strict h₆,strict h₇,strict h₈⟩

def band (h : i.Ready) : Band :=
  ⟨i.r.val,i.k.val,i.γ.val,i.ν.val,i.μ.val,i.x.val,
    h.hr,h.hr',h.hk,zero_lt_one.trans h.hγ,h.hν.le,h.hμ.le,h.hx.le⟩

structure Pass (h : i.Ready) : Prop where
  nu : (i.band h).ν < 2
  slope : let q := i.band h
    1/(2*√q.k) ≤ 0.795*(q.ν/q.γ)*(0.5-q.r-1/(q.k-1)^2)
  price : let q := i.band h
    (q.ν/q.γ+2.02*q.r)/√q.t₂ ≤ SignedNegative.endpoint q.r (q.ν/q.γ) q.k
  small : let q := i.band h
    q.M 0.15+1.335*q.ν*√(24*q.M 0.15) ≤ 36
  large : 4 ≤ 36*(i.band h).Z 11 2.3 0.15
  cost : 1/2+i.R.val ≤ i.P.val
  positive : 0 < (i.band h).finiteThreshold i.R.val i.P.val i.δ.val
  gate : let q := i.band h
    let t := q.finiteThreshold i.R.val i.P.val i.δ.val
    (q.finite i.u.val h.hu.le).rhs t < t^2

theorem sound (h : i.passes) : ∃ w : i.Ready, i.Pass w := by
  simp only [passes,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := h
  exact ⟨i.ready_sound hw,strict h₁,(strict h₂).le,(strict h₃).le,(strict h₄).le,
    (strict h₅).le,(strict h₆).le,strict h₇,strict h₈⟩

end Input
end SphericalCovering.SignedGate
