module

public import ChartAdaptive
public import ChartFixed

@[expose] public section
namespace SphericalCovering
open ChartFixed ChartDerivBox ChartGaussian.TestData

namespace ChartFixed.Spans
variable {A B : FixedBox} {E F : Enclosure} {x : ℝ}

lemma pt (h : A.Contains x) : Spans A (Bound.pt x) := ⟨h,h⟩

lemma add (h : Spans A E) (g : Spans B F) : Spans (A.add B) (Bound.plus E F) :=
  ⟨h.lo.add g.lo,h.hi.add g.hi⟩

lemma sub (h : Spans A E) (g : Spans B F) : Spans (A.sub B) (Bound.minus E F) :=
  ⟨h.lo.sub g.hi,h.hi.sub g.lo⟩

lemma opp (h : Spans A E) : Spans ((FixedBox.nat 0).sub A) (Bound.neg E) := by
  have hz : (FixedBox.nat 0).Contains 0 := by simpa using FixedBox.nat_at 0
  exact ⟨by simpa only [zero_sub,Bound.neg] using hz.sub h.hi,
    by simpa only [zero_sub,Bound.neg] using hz.sub h.lo⟩

lemma join (h : Spans A E) (g : Spans B F) : Spans (A.join B) (Bound.join E F) :=
  ⟨h.lo.join g.lo (Set.left_mem_Icc.mpr min_le_max),
   h.hi.join g.hi (Set.right_mem_Icc.mpr min_le_max)⟩

lemma mul (h : Spans A E) (g : Spans B F) : Spans (A.mul B) (Bound.times E F) := by
  have mn {x y : ℝ} (hx : (A.mul B).Contains x) (hy : (A.mul B).Contains y) :
      (A.mul B).Contains (min x y) := by
    rcases le_total x y with e|e
    · rwa [min_eq_left e]
    · rwa [min_eq_right e]
  have mx {x y : ℝ} (hx : (A.mul B).Contains x) (hy : (A.mul B).Contains y) :
      (A.mul B).Contains (max x y) := by
    rcases le_total x y with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  exact ⟨mn (mn (h.lo.mul g.lo) (h.hi.mul g.lo)) (mn (h.lo.mul g.hi) (h.hi.mul g.hi)),
    mx (mx (h.lo.mul g.lo) (h.hi.mul g.lo)) (mx (h.lo.mul g.hi) (h.hi.mul g.hi))⟩

lemma covers (h : Spans A E) (ok : A.ok = true) : Bound.Covers (box A) E :=
  ⟨(h.lo ok).1,(h.hi ok).2⟩

lemma pos (h : Spans A E) (ok : A.ok = true) (hp : 0 < A.lo) : 0 < E.lo :=
  (div_pos (by exact_mod_cast hp : 0 < (A.lo:ℝ)) S_pos).trans_le (h.lo ok).1

end ChartFixed.Spans

namespace ChartHighWide
open ChartFixed ChartDerivBox ChartAdaptive ChartQuotient.Input ChartGaussian.TestData

local infixl:65 " ⊞ " => FixedBox.add
local infixl:65 " ⊟ " => FixedBox.sub
local infixl:70 " ⊠ " => FixedBox.mul
local infixl:70 " ⊘ " => FixedBox.div

variable {n N a b k : ℕ}
open FixedBox (nat nat_at)

def loc (N a b : ℕ) := (ofGrid N a).join (ofGrid N b)
def denom (N a b : ℕ) := nat 1 ⊟ loc N a b ⊠ loc N a b
def h (n N a b : ℕ) := (mean (n-1) N a).join (mean (n-1) N b)
def H (n N a b : ℕ) := (mean n N a).join (mean n N b)
def gap (m N a b : ℕ) :=
  (mean m N a ⊟ ofGrid N a).join (mean m N b ⊟ ofGrid N b)
def hc (n N a b : ℕ) := (nat n ⊟ nat 1) ⊠ h n N a b ⊠ gap (n-1) N a b ⊘ denom N a b
def Hc (n N a b : ℕ) := nat n ⊠ H n N a b ⊠ gap n N a b ⊘ denom N a b

def raw (n N a b : ℕ) : Four FixedBox :=
  let d := denom N a b
  let c := loc N a b
  let g := gap (n-1) N a b
  let x := h n N a b
  let y := H n N a b
  let v := hc n N a b
  let w := Hc n N a b
  let α := nat 1 ⊟ nat 1 ⊘ nat n
  let L := y ⊘ x ⊘ d ⊠ ((nat n ⊠ y ⊟ (nat n ⊟ nat 1) ⊠ x ⊟ c) ⊠ g ⊘ d ⊞
    v ⊟ nat 1 ⊞ nat 2 ⊠ c ⊠ g ⊘ d)
  let u := (nat 0 ⊟ (w ⊠ g ⊞ y ⊠ (v ⊟ nat 1) ⊞ nat 2 ⊠ c ⊠ y ⊠ g ⊘ d)) ⊘ d
  let j := (nat 0 ⊟ v) ⊠ (y ⊟ α ⊠ c) ⊟ x ⊠ (w ⊟ α)
  ⟨w,L,u,j⟩

def rates (n N a b : ℕ) : Four FixedBox :=
  let R := raw n N a b
  let v := hc n N a b
  ⟨R.H ⊘ v,R.line ⊘ v,R.k₁ ⊘ v,R.k₂ ⊘ v⟩

noncomputable def group (n N a b : ℕ) : Group :=
  ⟨node n N a,node n N b,node n N (mid a b)⟩

noncomputable def boxes (B : Four FixedBox) : Four Enclosure :=
  ⟨box B.H,box B.line,box B.k₁,box B.k₂⟩

structure Tracks (A : Four FixedBox) (B : Four Enclosure) : Prop where
  axial : Spans A.H B.H
  line : Spans A.line B.line
  one : Spans A.k₁ B.k₁
  two : Spans A.k₂ B.k₂

def ok (A : Four FixedBox) : Bool := A.H.ok && A.line.ok && A.k₁.ok && A.k₂.ok

lemma Tracks.covers {A : Four FixedBox} {B : Four Enclosure} (t : Tracks A B) (v : ok A = true) :
    (boxes A).Covers B := by
  simp only [ok,Bool.and_eq_true] at v
  exact ⟨t.axial.covers v.1.1.1,t.line.covers v.1.1.2,t.one.covers v.1.2,t.two.covers v.2⟩

lemma grid_at (N a : ℕ) : (ofGrid N a).Contains (grid N a) := by
  simpa only [grid,Int.cast_natCast] using ChartFixed.grid_at N a

lemma mean_at {m : ℕ} {i : ℤ} (s : Site N i) (hm : 0 < m) :
    Spans (mean m N i) (exactMean m N i) := by
  obtain ⟨_,_,_,hl,_⟩ := s.bounds hm
  have hs : Spans (reciprocal m N i) (box (reciprocal m N i)) :=
    ⟨fun v => ⟨le_rfl,(hl v).1.trans (hl v).2⟩,fun v => ⟨(hl v).1.trans (hl v).2,le_rfl⟩⟩
  exact ⟨hs.hi.inv,hs.lo.inv⟩

structure Data (n N a b : ℕ) : Prop where
  dim : 3 < n
  left : valid n N a = true
  right : valid n N b = true

namespace Data
variable (q : Data n N a b)
include q

lemma low : Spans (h n N a b) (group n N a b).h :=
  (mean_at (site q.left).1 (by have := q.dim;omega : 0 < n-1)).join
    (mean_at (site q.right).1 (by have := q.dim;omega : 0 < n-1))

lemma high : Spans (H n N a b) (group n N a b).H :=
  (mean_at (site q.left).1 (by have := q.dim;omega : 0 < n)).join
    (mean_at (site q.right).1 (by have := q.dim;omega : 0 < n))

omit q in
lemma location (N a b : ℕ) : Spans (loc N a b) (Group.loc N a b) :=
  ⟨(grid_at N a).join (grid_at N b) Set.left_mem_uIcc,
    (grid_at N a).join (grid_at N b) Set.right_mem_uIcc⟩

omit q in
lemma denominator (N a b : ℕ) : Spans (denom N a b) (Group.denom N a b) :=
  (Spans.pt one).sub ((location N a b).mul (location N a b))

lemma gap_at : Spans (gap (n-1) N a b) (group n N a b).gap :=
  ((mean_at (site q.left).1 (by have := q.dim;omega : 0 < n-1)).sub (Spans.pt (grid_at N a))).join
    ((mean_at (site q.right).1 (by have := q.dim;omega : 0 < n-1)).sub (Spans.pt (grid_at N b)))

lemma Gap_at : Spans (gap n N a b) (group n N a b).Gap :=
  ((mean_at (site q.left).1 (by have := q.dim;omega : 0 < n)).sub (Spans.pt (grid_at N a))).join
    ((mean_at (site q.right).1 (by have := q.dim;omega : 0 < n)).sub (Spans.pt (grid_at N b)))

lemma speed : Spans (hc n N a b) ((group n N a b).hc n N a b) :=
  (((Spans.pt ((nat_at n).sub one)).mul q.low).mul q.gap_at).div (denominator N a b)

lemma axial : Spans (Hc n N a b) ((group n N a b).Hc n N a b) :=
  (((Spans.pt (nat_at n)).mul q.high).mul q.Gap_at).div (denominator N a b)

lemma raw_at : Tracks (raw n N a b) ((group n N a b).raw n N a b) := by
  have hd := denominator N a b
  have z := location N a b
  have alpha := Spans.pt (one.sub (one.div (nat_at n)))
  have v := q.speed
  have w := q.axial
  have y := q.high
  have x := q.low
  have g := q.gap_at
  have t := (Spans.pt two).mul z
  have f := (((Spans.pt (nat_at n)).mul y).sub ((Spans.pt ((nat_at n).sub one)).mul x)).sub z
  exact ⟨w,((y.div x).div hd).mul (((((f.mul g).div hd).add v).sub (Spans.pt one)).add
    ((t.mul g).div hd)),
    (((w.mul g).add (y.mul (v.sub (Spans.pt one)))).add (((t.mul y).mul g).div hd)).opp.div hd,
    (v.opp.mul (y.sub (alpha.mul z))).sub (x.mul (w.sub alpha))⟩

lemma rates_at : Tracks (rates n N a b) ((group n N a b).rates n N a b) := by
  obtain ⟨w,l,u,j⟩ := q.raw_at
  exact ⟨w.div q.speed,l.div q.speed,u.div q.speed,j.div q.speed⟩

end Data

def test (n N a b : ℕ) : Bool :=
  decide (3 < n ∧ a ≤ b ∧ b < N ∧ valid n N a = true ∧ valid n N b = true ∧
    valid n N (mid a b) = true ∧ (hc n N a b).ok = true ∧ 0 < (hc n N a b).lo)

lemma check (v : test n N a b = true) : (group n N a b).Check n N a b := by
  unfold test at v
  obtain ⟨hn,hab,hb,vl,vr,vm,ok,hp⟩ := of_decide_eq_true v
  have q : Data n N a b := ⟨hn,vl,vr⟩
  exact ⟨hn,hab,hb,node_at vl,node_at vr,node_at vm,lt_min (precise vl).2.2.1
    (precise vr).2.2.1,q.speed.pos ok hp⟩

def merge (A B : Four FixedBox) : Four FixedBox :=
  ⟨A.H.join B.H,A.line.join B.line,A.k₁.join B.k₁,A.k₂.join B.k₂⟩

lemma join_boxes (A B : Four FixedBox) :
    boxes (merge A B) = (boxes A).join (boxes B) := by
  have j (X Y : FixedBox) : box (X.join Y) = Bound.join (box X) (box Y) := by
    simp only [box,FixedBox.join,Bound.join,Int.cast_min,Int.cast_max,
      min_div_div_right S_pos.le,max_div_div_right S_pos.le]
  simp only [boxes,merge,Four.join,j]

def run (n N a : ℕ) : ℕ → Four FixedBox
  | 0 => rates n N a (a+1)
  | k+1 => merge (run n N a k) (rates n N (a+k+1) (a+k+2))

def single (n N a : ℕ) := test n N a (a+1) && ok (rates n N a (a+1))

def accept (n N a : ℕ) : ℕ → Bool
  | 0 => single n N a
  | k+1 => accept n N a k && single n N (a+k+1)

lemma single_sound (v : single n N a = true) :
    Wide n N a (a+1) (boxes (rates n N a (a+1))) := by
  obtain ⟨t,s⟩ := (Bool.and_eq_true _ _).mp v
  have c := check t
  unfold test at t
  obtain ⟨hn,_,_,vl,vr,_⟩ := of_decide_eq_true t
  have q : Data n N a (a+1) := ⟨hn,vl,vr⟩
  exact .widen (.leaf c) (q.rates_at.covers s)

/-- `k+1` successive unit cells. Every intermediate derivative is included. -/
theorem run_sound (v : accept n N a k = true) :
    Wide n N a (a+k+1) (boxes (run n N a k)) := by
  induction k with
  | zero => exact single_sound v
  | succ k ih =>
    rw [accept,Bool.and_eq_true] at v
    rw [run,join_boxes]
    exact .split (ih v.1) (single_sound v.2)

def range (ch : Channel) (A : Four FixedBox) (m : FixedBox) : FixedBox :=
  match ch with
  | .line => A.line
  | .kappa => A.k₁
  | .transverse => A.H ⊟ m ⊠ A.line
  | .correction => A.k₂ ⊟ m ⊠ A.k₁

def mag (X : FixedBox) := ((nat 0) ⊟ X).max X

def scale (g x y : FixedBox) := g ⊠ (nat 2 ⊠ g ⊞ (x ⊟ y).max (nat 0))

def le (X Y : FixedBox) : Bool := decide (X.ok = true ∧ Y.ok = true ∧ X.hi ≤ Y.lo)

variable {ch : Channel} {μ : Enclosure} {I : Hull} {m g x d : FixedBox} {t₀ t₁ D : ℝ}

lemma range_at {A : Four FixedBox} {B : Four Enclosure} (r : Tracks A B)
    (hm : Spans m μ) (ch : Channel) : Spans (range ch A m) (ch.range B μ) := by
  cases ch with
  | line => exact r.line
  | kappa => exact r.one
  | transverse => exact r.axial.sub (hm.mul r.line)
  | correction => exact r.two.sub (hm.mul r.one)

lemma zero : (nat 0).Contains 0 := by simpa using nat_at 0

lemma mag_at {A : FixedBox} {E : Enclosure} (s : Spans A E) :
    (mag A).Contains (Bound.mag E) := s.opp.hi.max s.hi

lemma scale_at (v : valid n N a = true) (hg : g.Contains I.gap.hi) (hx : x.Contains I.h.hi) :
    (scale g x (mean (n-1) N a)).Contains (Wide.scale I (node n N a)) := by
  obtain ⟨s,hn,_⟩ := site v
  exact hg.mul ((two.mul hg).add ((hx.sub (mean_at s (by omega : 0 < n-1)).lo).max zero))

lemma le_sound {A B : FixedBox} {u w : ℝ} (ha : A.Contains u) (hb : B.Contains w)
    (v : le A B = true) : u ≤ w := by
  unfold le at v
  obtain ⟨va,vb,h⟩ := of_decide_eq_true v
  exact (ha va).2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h : (A.hi:ℝ) ≤ B.lo)
    S_pos.le).trans (hb vb).1)

lemma tracks {A : Four FixedBox} (q : Wide n N a b (boxes A))
    (hab : a ≤ b) : Tracks A (boxes A) := by
  have r := (q.sound (Set.left_mem_Icc.mpr (grid_mono N hab))).2
  exact ⟨spans_of_order (r.axial.1.trans r.axial.2),spans_of_order (r.line.1.trans r.line.2),
    spans_of_order (r.one.1.trans r.one.2),spans_of_order (r.two.1.trans r.two.2)⟩

def charge (n N i : ℕ) (A : Four FixedBox) (ch : Channel) (m g x d : FixedBox) : Bool :=
  le ((mag (range ch A m)).sq ⊠ scale g x (mean (n-1) N i)) d.sq

/-- A checked derivative hull is reusable for any subinterval, any chart
whose reference window it contains, and all four error channels. -/
theorem deriv {i j : ℕ} {A : Four FixedBox} (q : Wide n N a b (boxes A))
    (hab : a ≤ b) (v : valid n N i = true) (hi : a ≤ i) (hj : j ≤ b)
    (ht : grid N a ≤ t₀) (hu : t₁ ≤ grid N b) (hm : Spans m μ)
    (hg : g.Contains I.gap.hi) (hx : x.Contains I.h.hi) (hd : d.Contains D)
    (p : charge n N i A ch m g x d = true) :
    Tree n I μ t₀ t₁ ch D (grid N i) (grid N j) := by
  refine .deriv q (node_at v) hi hj ht hu ?_
  exact le_sound ((mag_at (range_at (tracks q hab) hm ch)).sq.mul (scale_at v hg hx)) hd.sq p

set_option maxRecDepth 20000 in
theorem sample : Wide 101 4096 2048 2050 (boxes (run 101 4096 2048 1)) := by
  apply run_sound (k := 1)
  decide +kernel

set_option maxRecDepth 20000 in
/-- The two-cell hull can be used even when only one of the cells is being
charged. Here the reference may be anywhere in the wider interval. -/
theorem sample_transverse
    (ht : grid 4096 2048 ≤ t₀) (hu : t₁ ≤ grid 4096 2050)
    (hm : Spans ⟨700000000000,780000000000,true⟩ μ)
    (hg : I.gap.hi ∈ Set.Icc (0:ℝ) (2/100)) (hx : I.h.hi ∈ Set.Icc (0:ℝ) (52/100)) :
    Tree 101 I μ t₀ t₁ .transverse (4/100) (grid 4096 2048) (grid 4096 2049) := by
  apply deriv (g := ⟨0,20000000000,true⟩) (x := ⟨0,520000000000,true⟩)
    (d := FixedBox.point 40000000000) sample (by decide)
    (narrow_valid ChartFixed.sample.2.2.2.2.1) le_rfl (by decide) ht hu hm
  · intro _; norm_num [FixedBox.S]; constructor <;> linarith [hg.1,hg.2]
  · intro _; norm_num [FixedBox.S]; constructor <;> linarith [hx.1,hx.2]
  · intro _; norm_num [FixedBox.point,FixedBox.S]
  · decide +kernel

end ChartHighWide
end SphericalCovering
