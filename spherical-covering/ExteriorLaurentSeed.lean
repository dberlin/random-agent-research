module

public import ExteriorLaurentInput

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real Finset JetAssembly AxisPolynomial

variable {stride w n : ℕ} {x y : ℂ} {s : Strip} {K : ℝ}

namespace SeedTest

private lemma mulReal {A B : Laurent stride w} {a b : ℝ}
    (ha : Eval x y A a) (hb : Eval x y B b) : Eval x y (A*B) ((a*b : ℝ):ℂ) := by
  rw [Complex.ofReal_mul]
  exact ha.mul hb

/-- At the left endpoint the shifted modes alternate, before any charge. -/
def left : Modes stride w → Laurent stride w
  | [] => 0
  | a::l => a - left l

def initial (p : Modes stride w) (v : Laurent stride w) : Bool :=
  decide ((left p - v).charge ≤ 1/10^21)

/-- Horner's rule for `t * row t l`, with exactly one denominator per entry. -/
def correction : List ℤ → Laurent stride w
  | [] => 0
  | a::l => tParam * (rat a 1 + correction l)

def center (l : List ℤ) : Laurent stride w :=
  rat 250662827463100050241 (2*10^20) * (1 + correction l * rat 1 C14.den.natAbs)

private lemma eval_left {p : Modes stride w} {c : List ℂ} (h : List.Forall₂ (Eval x y) p c) :
    ∃ z : ℂ, Eval x y (left p) z ∧ z.re = ∑ k ∈ range c.length, (c[k]?.getD 0).re * (-1)^k := by
  induction h with
  | nil => exact ⟨0,eval_zero x y,by simp⟩
  | cons ha _ ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨_,ha.sub hz,?_⟩
    rw [Complex.sub_re,he,List.length_cons,sum_range_succ']
    simp [pow_succ,sum_neg_distrib,sub_eq_add_neg,add_comm]

private lemma initial_sound {p : Modes stride w} {f : ℝ → ℝ} {v : Laurent stride w} {r : ℝ}
    (g : Grid s n K x y) (hp : Realizes x y p f) (hv : Eval x y v r) (h : initial p v) :
    |f 0 - r| ≤ 1/10^21 := by
  obtain ⟨c,hc,rfl⟩ := hp
  obtain ⟨z,hz,he⟩ := eval_left hc
  rw [Series.eval_zero,← he]
  rw [initial,decide_eq_true_eq,← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  simpa only [Complex.sub_re,Complex.ofReal_re] using ((hz.sub hv).bound g.hx g.hy).trans h

private lemma eval_correction (g : Grid s n K x y) (l : List ℤ) :
    Eval x y (correction l : Laurent stride w) ((1/n*P.row (1/n) l : ℝ):ℂ) := by
  induction l with
  | nil => simpa [P.row,Dense.eval,correction] using (eval_zero (s := stride) (w := w) x y)
  | cons a l ih =>
    have ha : Eval x y (rat a 1 : Laurent stride w) (a:ℂ) := by
      simpa using (eval_rat (s := stride) (w := w) x y a (b := 1) (by decide))
    change Eval x y _ ((1/n*((a:ℝ)+1/n*P.row (1/n) l) : ℝ):ℂ)
    rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_intCast]
    exact g.eval_tParam.mul (ha.add ih)

private lemma eval_center (g : Grid s n K x y) (l : List ℤ) :
    Eval x y (center l : Laurent stride w) (Seed.center l (1/n)) := by
  have hm : Eval x y (rat 250662827463100050241 (2*10^20) : Laurent stride w)
      ((Seed.midpoint:ℝ):ℂ) := by
    convert eval_rat x y 250662827463100050241 (b := 2*10^20) (by decide) using 1
    norm_num [Seed.midpoint,Substitution.root]
  have hd : Eval x y (rat 1 C14.den.natAbs : Laurent stride w) ((1/C14.den:ℝ):ℂ) := by
    convert eval_rat x y 1 (b := C14.den.natAbs) (by decide) using 1
    norm_num [C14.den]
  rw [Seed.center,div_eq_mul_one_div _ (C14.den:ℝ),Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_mul]
  exact hm.mul ((eval_one x y).add ((eval_correction g l).mul hd))

/-- Common signed expansion for the two cleared equations. -/
def equation (d v t α β : Laurent stride w) (p q : Modes stride w) : Modes stride w :=
  addSeries (subSeries (subSeries (scale (d*d) q) (scale (t*(v*v)) (mulT (mulT q))))
    (scale α (mulT p))) (constant β)

def check (l : Modes stride w) := seed (measure (charges l) l.length)

def defects (s : Strip) (c b : Laurent stride w) (u : Channels stride w) : Bool :=
  let d := dParam s
  let v := vParam s
  check (equation d v tParam (c*(v*v)) (b*v*d) u.p (dT u.p)) &&
    check (equation d v tParam (c*v*d) (b*(d*d)) u.p u.q)

private lemma equation_sound {D V T A B : Laurent stride w} {p q : Modes stride w}
    {d v t α β : ℝ} {f h : ℝ → ℝ} (g : Grid s n K x y) (hd : 0.975 ≤ d)
    (hD : Eval x y D d) (hV : Eval x y V v) (hT : Eval x y T t)
    (hA : Eval x y A α) (hB : Eval x y B β) (hp : Realizes x y p f) (hq : Realizes x y q h)
    (hc : check (equation D V T A B p q)) :
    Series.Small d (fun z => (d^2-t*v^2*z^2)*h z - α*z*f z + β) := by
  have h₁ := mulReal hD hD
  have h₂ := mulReal hT (mulReal hV hV)
  have rep := (((hq.scale h₁).sub (hq.mulT.mulT.scale h₂)).sub (hp.mulT.scale hA)).add
    (Realizes.constant hB)
  convert seed_sound hd (rep.represents g.hx g.hy) hc using 1
  funext z
  ring

private lemma defects_sound {u : Channels stride w} {a : Pair} {C B : Laurent stride w} {c b : ℝ}
    (hs : s.Covers n K) (g : Grid s n K x y) (hu : u.Rep x y a)
    (hc : Eval x y C c) (hb : Eval x y B b) (h : defects s C B u) :
    Seed.Defects (1/n) (Axis.speed n K) c b a.p a.q := by
  have hd := (jet_domain hs (z := 0) ⟨le_rfl,zero_le_one⟩).d_lower
  have hD := g.eval_dParam (stride := stride) (w := w)
  have hV := g.eval_vParam (stride := stride) (w := w)
  have hT := g.eval_tParam (stride := stride) (w := w)
  obtain ⟨_,hp,_⟩ := hu.1.represents_le g.hx g.hy (le_max_left u.p.length u.q.length)
  obtain ⟨_,hq,_⟩ := hu.2.represents_le g.hx g.hy (le_max_right u.p.length u.q.length)
  rw [defects,Bool.and_eq_true] at h
  refine Series.seed_defects (by linarith only [hd]) (d_speed hs) hp hq ?_ ?_
  · unfold Series.diagonal
    refine equation_sound g hd hD hV hT ?_ ?_ hu.1 hu.1.dT h.1
    · rw [sq ((√K)^2-1)]; exact mulReal hc (mulReal hV hV)
    · exact mulReal (mulReal hb hV) hD
  · unfold Series.transverse
    refine equation_sound g hd hD hV hT ?_ ?_ hu.1 hu.2 h.2
    · exact mulReal (mulReal hc hV) hD
    · rw [sq]; exact mulReal hb (mulReal hD hD)

end SeedTest
open SeedTest

def seeds (s : Strip) (u : Input stride w) : Bool :=
  initial u.M.p (center C14.coeff₀) && initial (u.Q 1).p (center C14.coeff₁) && initial u.G.p 1 &&
    defects s (1-tParam) 1 u.M && defects s 1 1 (u.Q 1) && defects s (1-tParam) 0 u.G

theorem seeds_sound {u : Input stride w} {a : Approx} (hs : s.Covers n K) (g : Grid s n K x y)
    (hu : u.Rep x y a) (h : seeds s u) : Seeds n K a := by
  simp only [seeds,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm,hn⟩,hg⟩,hm'⟩,hn'⟩,hg'⟩ := h
  have h₁ : Eval x y (1 : Laurent stride w) ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]; exact eval_one x y
  have h₀ : Eval x y (0 : Laurent stride w) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact eval_zero x y
  have hc : Eval x y (1-tParam : Laurent stride w) ((1-1/n:ℝ):ℂ) := by
    rw [Complex.ofReal_sub]; exact h₁.sub g.eval_tParam
  exact ⟨initial_sound g hu.M.1 (eval_center g _) hm,
    initial_sound g (hu.Q 1).1 (eval_center g _) hn,initial_sound g hu.G.1 h₁ hg,
    defects_sound hs g hu.M hc h₁ hm',defects_sound hs g (hu.Q 1) h₁ h₁ hn',
    defects_sound hs g hu.G hc h₀ hg'⟩

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
