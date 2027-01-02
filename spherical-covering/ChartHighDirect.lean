module

public import ChartHighWide

@[expose] public section
namespace SphericalCovering.ChartHighDirect
open ChartFixed ChartDerivBox ChartAdaptive ChartQuotient.Input ChartGaussian.TestData
open ChartHighWide ChartEndpoint
open FixedBox (nat nat_at)

local infixl:65 " ⊞ " => FixedBox.add
local infixl:65 " ⊟ " => FixedBox.sub
local infixl:70 " ⊠ " => FixedBox.mul
local infixl:70 " ⊘ " => FixedBox.div

variable {n N a b : ℕ} {i j : ℤ} {l u t₀ t₁ D p : ℝ} {I : Hull} {μ : Enclosure}
  {ch : Channel} {A R : Four FixedBox} {m d f : FixedBox}

/-- Keep the group or southern endpoints abstract: the direct charge
only needs to know a box containing both ends of each value interval. -/
def Certified (n : ℕ) (l u : ℝ) (A : Four FixedBox) :=
  ∃ B : Four Enclosure, Values n l u B ∧ Tracks A B

noncomputable def reference (I : Hull) : Four Enclosure := ⟨I.H,I.line,I.k₁,I.k₂⟩

def diff (A R : Four FixedBox) : Four FixedBox :=
  ⟨A.H ⊟ R.H,A.line ⊟ R.line,A.k₁ ⊟ R.k₁,A.k₂ ⊟ R.k₂⟩

def bound (ch : Channel) (A R : Four FixedBox) (m : FixedBox) : FixedBox :=
  let B := diff A R
  match ch with
  | .kappa => ((nat 0) ⊟ B.k₁).max (nat 0)
  | _ => mag (ChartHighWide.range ch B m)

def check (ch : Channel) (A R : Four FixedBox) (m d f : FixedBox) :=
  ChartHighWide.le (bound ch A R m).sq (d.sq ⊠ f)

lemma bound_at {B : Four Enclosure} (v : Tracks A B) (r : Tracks R (reference I))
    (hm : Spans m μ) (ch : Channel) : (bound ch A R m).Contains (ch.directBound B I μ) := by
  have e : Tracks (diff A R) ⟨Bound.minus B.H I.H,Bound.minus B.line I.line,
      Bound.minus B.k₁ I.k₁,Bound.minus B.k₂ I.k₂⟩ :=
    ⟨v.axial.sub r.axial,v.line.sub r.line,v.one.sub r.one,v.two.sub r.two⟩
  cases ch with
  | kappa => exact e.one.opp.hi.max ChartHighWide.zero
  | line => exact mag_at e.line
  | transverse => exact mag_at (range_at e hm .transverse)
  | correction => exact mag_at (range_at e hm .correction)

/-- One executable comparison for any direct leaf, including the
one-sided κ₁ deficit. The floor can be shared by all four channels. -/
theorem direct (v : Certified n l u A) (r : Tracks R (reference I)) (hm : Spans m μ)
    (hd : d.Contains D) (hp : f.Contains p) (floor : Floor n I l u p)
    (pass : check ch A R m d f = true) : Tree n I μ t₀ t₁ ch D l u := by
  obtain ⟨B,hB,h⟩ := v
  exact .direct hB floor (le_sound (bound_at h r hm ch).sq (hd.sq.mul hp) pass)

/-! ## Interpolation on the nonnegative side -/

def center (n N a : ℕ) : Four FixedBox :=
  let c := ofGrid N a
  let x := mean (n-1) N a
  let y := mean n N a
  let k := nat 1 ⊘ nat n
  let e := x ⊠ (nat 1 ⊟ ((nat n ⊟ nat 1) ⊘ nat n ⊠ c) ⊘ y)
  let w := y ⊠ ((x ⊟ c) ⊘ (nat 1 ⊟ c.sq))
  ⟨y,w ⊘ x,k ⊟ w,k ⊟ y ⊠ e⟩

lemma center_at (v : valid n N a = true) : Tracks (center n N a) (node n N a).toFour := by
  obtain ⟨s,hn,_⟩ := site v
  have x := mean_at s (by omega : 0 < n-1)
  have y := mean_at s (by omega : 0 < n)
  have c := ChartHighWide.grid_at N a
  have k := Spans.pt (one.div (nat_at n))
  have e := x.mul ((Spans.pt one).sub ((Spans.pt (((nat_at n).sub one).div (nat_at n) |>.mul c)).div y))
  have w := y.mul ((x.sub (Spans.pt c)).div (Spans.pt (one.sub c.sq)))
  exact ⟨y,w.div x,k.sub w,k.sub (y.mul e)⟩

def offset (N a b : ℕ) :=
  let r := ofGrid N ((b-a+1)/2 : ℕ)
  (nat 0 ⊟ r).join r

lemma offset_at (N a b : ℕ) : Spans (offset N a b) ⟨-radius N a b,radius N a b⟩ := by
  have r := ChartHighWide.grid_at N ((b-a+1)/2)
  have s : (nat 0 ⊟ ofGrid N ((b-a+1)/2 : ℕ)).Contains (-radius N a b) := by
    simpa only [zero_sub,radius] using ChartHighWide.zero.sub r
  exact ⟨s.join r Set.left_mem_uIcc,s.join r Set.right_mem_uIcc⟩

def values (n N a b : ℕ) : Four FixedBox :=
  let z := center n N (mid a b)
  let r := raw n N a b
  let w := offset N a b
  ⟨H n N a b,z.line ⊞ w ⊠ r.line,z.k₁ ⊞ w ⊠ r.k₁,z.k₂ ⊞ w ⊠ r.k₂⟩

theorem positive (v : test n N a b = true) :
    Certified n (grid N a) (grid N b) (values n N a b) := by
  refine ⟨_,.group (ChartHighWide.check v),?_⟩
  unfold test at v
  obtain ⟨hn,_,_,vl,vr,vm,_⟩ := of_decide_eq_true v
  have q : Data n N a b := ⟨hn,vl,vr⟩
  have z := center_at vm
  have w := offset_at N a b
  have r := q.raw_at
  exact ⟨q.high,z.line.add (w.mul r.line),z.one.add (w.mul r.one),z.two.add (w.mul r.two)⟩

/-! ## Southern blocks, including a right endpoint exactly at zero -/

def southern (n N : ℕ) (i j : ℤ) : Four FixedBox :=
  let c := ofGrid N i
  let d := nat 1 ⊟ c.sq
  let g := mean (n-1) N i ⊟ c
  let x := mean n N i
  let y := mean n N j
  let k := nat 1 ⊘ nat n
  let low := k ⊟ y ⊠ g ⊘ d
  let high := k ⊟ x ⊠ (mean (n-1) N j ⊟ ofGrid N j)
  ⟨x.join y,(nat 0).join (g ⊘ d.sqrt),low.join high,(nat 0).join k⟩

def southTest (n N : ℕ) (i j : ℤ) : Bool :=
  decide (i ≤ j ∧ j ≤ 0 ∧ valid n N i = true ∧ valid n N j = true)

theorem south (v : southTest n N i j = true) :
    Certified n ((i:ℝ)/N) ((j:ℝ)/N) (southern n N i j) := by
  unfold southTest at v
  obtain ⟨_,hj,vi,vj⟩ := of_decide_eq_true v
  obtain ⟨s,hn,_⟩ := site vi
  have t := (site vj).1
  have hb : (j:ℝ)/N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) (by positivity)
  refine ⟨_,.south s.inside.1 hb (edge_at vi) (edge_at vj) (precise vi).2.2.2.le
    (hb.trans (precise vj).2.2.1.le),?_⟩
  have x := mean_at s (by omega : 0 < n)
  have y := mean_at t (by omega : 0 < n)
  have c := ChartFixed.grid_at N i
  have d := one.sub c.sq
  have g := (mean_at s (by omega : 0 < n-1)).hi.sub c
  have k := one.div (nat_at n)
  have low := k.sub ((y.hi.mul g).div d)
  have high := k.sub (x.lo.mul ((mean_at t (by omega : 0 < n-1)).lo.sub (ChartFixed.grid_at N j)))
  have z := ChartHighWide.zero
  exact ⟨x.join y,⟨z.join (g.div d.sqrt) Set.left_mem_uIcc,z.join (g.div d.sqrt) Set.right_mem_uIcc⟩,
    ⟨low.join high Set.left_mem_uIcc,low.join high Set.right_mem_uIcc⟩,
    ⟨z.join k Set.left_mem_uIcc,z.join k Set.right_mem_uIcc⟩⟩

set_option maxRecDepth 20000 in
theorem sample_positive : test 101 4096 2048 2064 = true ∧ ok (values 101 4096 2048 2064) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem sample_south : southTest 101 4096 (-2304) (-2048) = true ∧
    ok (southern 101 4096 (-2304) (-2048)) = true := by
  decide +kernel

end SphericalCovering.ChartHighDirect
