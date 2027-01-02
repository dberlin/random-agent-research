module

public import ChartEarlyPanelCells

@[expose] public section
namespace SphericalCovering.ChartEarly.PanelTree
open Real Set ChartConcentration ChartFixed ChartQuotient.Input ChartHighTree ChartGaussian.TestData
open ChartDerivBox ChartAdaptive ChartMesh ChartProjection Concentration
open PanelCells (Block sample inputs tests)
open FixedBox (nat point point_at nat_at)

/-! A single signed exit tree for all twenty references. The hull b frame is
narrowed only in the three fields whose quotient controls the negative
quadratic coefficient; evaluating that quotient across sites loses too much. -/

variable (b : Block)

def v (i : ℕ) : FixedBox :=
  let p := sample b i
  (p.H 41).mul ((p.gap 41).div ((nat 1).sub p.c.sq))
def line (i : ℕ) := (v b i).div ((sample b i).h 41)
def deficit (i : ℕ) := ((nat 1).div (nat 41)).sub (v b i)
def correction (i : ℕ) := ((nat 1).div (nat 41)).sub (((sample b i).H 41).mul ((sample b i).ell 41))

def nests (B A : FixedBox) := le (point B.lo) A && le A (point B.hi)

def testsFrame (frame : Frame) (γ : ℤ) (i : ℕ) :=
  let p := sample b i
  nests frame.h (p.h 41) && nests frame.ref.H (p.H 41) && nests frame.ell (p.ell 41) &&
  nests frame.gap (p.gap 41) && nests frame.mult (p.C 41) && nests frame.ref.line (line b i) &&
  nests frame.ref.k₁ (deficit b i) && nests frame.ref.k₂ (correction b i) &&
  le ((point γ).mul (point (deficit b i).hi))
    ((point (line b i).lo).mul (point (p.ell 41).lo))

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

variable {i : ℕ}
variable {b} {frame : Frame} {γ : ℤ}

noncomputable section
variable {K r u ρ σ R : ℝ} {h : Initial 41 r}

def hull (b : Block) (frame : Frame) (i : ℕ) (K : ℝ) : Hull :=
  let p := sample b i
  ⟨box frame.h,box frame.ref.H,box (p.ell 41),box frame.gap,box frame.mult,box (line b i),
    box (deficit b i),box frame.ref.k₂,Bound.pt (exitPsi 41 p.t),Bound.pt (budget 41 p.t K)⟩

private lemma nest {A B : FixedBox} {x : ℝ} (hx : A.Contains x) (hv : nests B A = true) :
    (box A).Contains x ∧ Spans B (box A) ∧ (box B).lo ≤ (box A).lo ∧ (box A).hi ≤ (box B).hi := by
  simp only [nests,le,Bool.and_eq_true,decide_eq_true_eq] at hv
  have h := hx hv.1.1.2
  have hl : (box B).lo ≤ (box A).lo := div_le_div_of_nonneg_right (by exact_mod_cast hv.1.2) S_pos.le
  have hr : (box A).hi ≤ (box B).hi := div_le_div_of_nonneg_right (by exact_mod_cast hv.2.2) S_pos.le
  exact ⟨h,⟨fun _ => ⟨hl,h.1.trans (h.2.trans hr)⟩,fun _ => ⟨hl.trans (h.1.trans h.2),hr⟩⟩,hl,hr⟩

private lemma spans {A : FixedBox} {x : ℝ} (h : (box A).Contains x) : Spans A (box A) :=
  spans_of_order (h.1.trans h.2)

lemma frame_fit {μ : Enclosure} (hi : tests b i = true) (ha : testsFrame b frame γ i = true)
    (hgap : 0 < (box frame.gap).hi) (hμ : Spans frame.mu μ)
    (htlo : grid 4096 frame.lo ≤ (sample b i).t) (hthi : (sample b i).t ≤ grid 4096 frame.hi)
    (K : ℝ) :
    (hull b frame i K).Contains 41 (sample b i).t K ∧
    ChartHighTree.Fits frame (hull b frame i K) μ (sample b i).t (sample b i).t ∧
    (box frame.ref.k₁).lo ≤ (hull b frame i K).k₁.lo ∧ (hull b frame i K).k₁.hi ≤ (box frame.ref.k₁).hi ∧
    (box frame.ref.line).lo ≤ (hull b frame i K).line.lo ∧ (hull b frame i K).line.hi ≤ (box frame.ref.line).hi ∧
    (box frame.ell).lo ≤ (hull b frame i K).ell.lo ∧
    val γ*(hull b frame i K).k₁.hi ≤ (hull b frame i K).line.lo*(hull b frame i K).ell.lo := by
  simp only [testsFrame,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,hHh⟩,c⟩,d⟩,e⟩,f⟩,g⟩,j⟩,k⟩ := ha
  obtain ⟨hh,hH,hc,he,_,hm,_⟩ := inputs hi
  have hg := hh.sub hc
  have hv := hH.mul (hg.div (one.sub hc.sq))
  have x := ExitMesh.mem hh a
  have y := ExitMesh.mem hH hHh
  obtain ⟨t,st,lt',_⟩ := nest he c
  have w := ExitMesh.mem hg d
  have q := ExitMesh.mem hm e
  obtain ⟨z,sz,lz,uz⟩ := nest (hv.div hh) f
  obtain ⟨p,sp,lp,up⟩ := nest ((one.div (nat_at 41)).sub hv) g
  have m := ExitMesh.mem ((one.div (nat_at 41)).sub (hH.mul he)) j
  have h₁ := le_sound k ((point_at γ).mul (point_at (deficit b i).hi))
    ((point_at (line b i).lo).mul (point_at ((sample b i).ell 41).lo))
  have hs : val γ*(hull b frame i K).k₁.hi ≤ (hull b frame i K).line.lo*(hull b frame i K).ell.lo := by
    exact h₁
  refine ⟨⟨x,y,t,w,q,z,p,m,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩,
    ⟨spans x,st,spans q,(spans w).hi,hgap,⟨spans y,sz,sp,spans m⟩,hμ,htlo,hthi⟩,lp,up,lz,uz,lt',hs⟩

/-- Shared transfer from one signed plan at the low exit floor. The
κ₁ charge is one-sided, so use its direct bound for the final tail. -/
lemma charges {l U E : ℝ} {I : Hull} {a mass dL dT dJ eL eT eJ z : ℤ} {p : Plan a 3584}
    (hx : I.Contains 41 h.t (capParameter 41 r))
    (fit : Fits frame I (band 41 l U) h.t h.t)
    (hu : u ∈ Icc l U) (hl : 1 ≤ l) (hU : U ≤ 41)
    (hh : I.h.hi ≤ 0.38) (hk : I.k₁.hi ≤ 0.003) (ht : 0.308 ≤ h.t)
    (he : 0 ≤ E) (he' : 0.001095^2*val mass ≤ E^2)
    (hv : (evaluate 41 frame .kappa (point 1095000000) p &&
      verify 41 frame .line (point dL) (point mass) (point eL) z p &&
      verify 41 frame .transverse (point dT) (point mass) (point eT) z p &&
      verify 41 frame .correction (point dJ) (point mass) (point eJ) z p) = true) :
    Charges h u (atGrid a) (val mass) E (val eL) (val eT) (val eJ) := by
  have hs : h.t ∈ Icc h.t h.t := ⟨le_rfl,le_rfl⟩
  have hm : (band 41 l U).Contains (ChartRefine.mu 41 u) := by
    norm_num [band,Enclosure.Contains,ChartRefine.mu]
    constructor <;> linarith only [hu.1,hu.2]
  have hm' : ChartRefine.mu 41 u ∈ Icc (0:ℝ) 1 := by
    norm_num [ChartRefine.mu]; constructor <;> linarith only [hu.1,hu.2,hl,hU]
  simp only [Bool.and_eq_true] at hv
  have m := point_at mass
  have hL := verify_sound fit (point_at _) m (point_at _) hv.1.1.2
  have hT := verify_sound fit (point_at _) m (point_at _) hv.1.2
  have hJ := verify_sound fit (point_at _) m (point_at _) hv.2
  have cut := (tree fit (point_at _) hv.1.1.1).sound hx hs hm
  rw [show atGrid 3584 = 7/8 by norm_num [atGrid],
    show (1095000000:ℤ)/(FixedBox.S:ℝ) = 0.001095 by norm_num [FixedBox.S]] at cut
  refine ⟨⟨he,0.001095,7/8,he',cut,?_⟩,hL.sound hx hs hm hm',
    hT.sound hx hs hm hm',hJ.sound hx hs hm hm'⟩
  intro c hc
  have hp := kappaOne_pos (by decide : 3 ≤ 41)
    (show c ∈ Ico (0:ℝ) 1 from ⟨(by norm_num : (0:ℝ) ≤ 7/8).trans hc.1,hc.2⟩)
  have hu' : kappaOne 41 h.t ≤ 0.003 := hx.k₁.2.trans hk
  have he : 4*(h.ref.h-h.t) ≤ 7/8-h.ref.h := by
    have hh' : h.ref.h ≤ 0.38 := hx.h.2.trans hh
    linarith only [hh',ht]
  have ht₀ := ChartEdge.tail_floor (h := h) (by norm_num : (7/8:ℝ) ∈ Ioo 0 1) hc
    (by norm_num : (0:ℝ) ≤ 4) he
  have ht₁ : 16 ≤ exp (4:ℝ) := by
    rw [show (4:ℝ) = 1+1+1+1 by norm_num,exp_add,exp_add,exp_add]
    have ha : 2 ≤ exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 4 using 1 <;> ring
  refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hp.le |>.trans hu')
    (by norm_num : (0:ℝ) ≤ 0.003)) 2).trans ?_
  linarith only [ht₀,ht₁]

end
end SphericalCovering.ChartEarly.PanelTree
