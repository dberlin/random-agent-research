module

public import ChartEarlyWideMesh
public import ChartEarlyWideCells
public import ChartEarlyPanelTree
public import ChartEarlySharpAdaptive
public import ChartEarlySharpCut

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide
open Real Set ChartConcentration ChartFixed ChartQuotient.Input ChartHighTree ChartGaussian.TestData
open ChartDerivBox ChartAdaptive ChartMesh ChartProjection Concentration
open FixedBox (nat point point_at nat_at)

/-! A single signed exit tree for all twenty references. The hull is
narrowed only in the three fields whose quotient controls the negative
quadratic coefficient; evaluating that quotient across sites loses too much. -/

def v (i : ℕ) := PanelTree.v block i
def line (i : ℕ) := PanelTree.line block i
def deficit (i : ℕ) := PanelTree.deficit block i
def correction (i : ℕ) := PanelTree.correction block i
def nests (B A : FixedBox) := PanelTree.nests B A

def testsFrame (i : ℕ) := PanelTree.testsFrame block frame 1192000000000 i

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

variable {i : ℕ}
lemma frame_ok (hi : i < 20) : testsFrame i = true := by interval_cases i <;> decide +kernel

noncomputable section
variable {K r u ρ σ R : ℝ} {h : Initial 41 r}

def hull (i : ℕ) (K : ℝ) : Hull := PanelTree.hull block frame i K

private lemma frame_fit (hi : i < 20) (K : ℝ) :
    (hull i K).Contains 41 (sample i).t K ∧
    ChartHighTree.Fits frame (hull i K) (band 41 6 6.31) (sample i).t (sample i).t ∧
    (box frame.ref.k₁).lo ≤ (hull i K).k₁.lo ∧ (hull i K).k₁.hi ≤ (box frame.ref.k₁).hi ∧
    (box frame.ref.line).lo ≤ (hull i K).line.lo ∧ (hull i K).line.hi ≤ (box frame.ref.line).hi ∧
    (box frame.ell).lo ≤ (hull i K).ell.lo ∧
    1.192*(hull i K).k₁.hi ≤ (hull i K).line.lo*(hull i K).ell.lo := by
  rw [show (1.192:ℝ) = val 1192000000000 by norm_num [val,FixedBox.S]]
  apply PanelTree.frame_fit (b := block) (frame := frame) (i := i) (pass hi) (frame_ok hi)
  · norm_num [frame,box,FixedBox.S]
  · constructor <;> norm_num [FixedBox.Contains,frame,band,FixedBox.S,ChartRefine.mu]
  · norm_num [frame,grid,Cell.t,PanelCells.sample,PanelCells.probe,block]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  · norm_num [frame,grid,Cell.t,PanelCells.sample,PanelCells.probe,block]
    linarith only [show (i:ℝ) ≤ 19 by exact_mod_cast (show i ≤ 19 by omega)]

def costs : ChartRadiusBox.Box := ⟨0.134,-1.192,0.282,0.564,1.017,0.063⟩

lemma components (hi : i < 20) (K : ℝ) :
    Components 41 (hull i K) costs 0.00983 0.000386 0.04332 0.05459 0.0074 := by
  obtain ⟨_,_,hk,hk',hl,hl',he,hr⟩ := frame_fit hi K
  norm_num [box,frame,FixedBox.S] at hk hk' hl hl' he
  have hp : 0 < (hull i K).k₁.lo := by linarith only [hk]
  have hu : 0 < (hull i K).k₁.hi := by
    have hv := (frame_fit hi K).1.k₁
    exact hp.trans_le (hv.1.trans hv.2)
  have hs : 0.053705 ≤ √(hull i K).k₁.lo := le_sqrt_of_sq_le (by linarith only [hk])
  have hv : nu 41 ≤ 1.397 := by rw [nu,sqrt_le_iff]; norm_num
  have hv' : (hull i K).line.hi ≤ 0.059139 := by linarith only [hl']
  have hL : nu 41*(hull i K).line.hi ≤ 1.397*0.059139 :=
    (mul_le_mul_of_nonneg_left hv' (nu_nonneg _)).trans (mul_le_mul_of_nonneg_right hv (by norm_num))
  refine ⟨hp,by linarith only [hl],by linarith only [he],by norm_num [costs],?_,?_,?_,?_,?_,?_⟩
  all_goals rw [div_le_iff₀ (by positivity)]
  all_goals norm_num [costs]
  all_goals linarith only [hk,hr,hs,hv,hL]

private lemma charges (hi : i < 20) (ht : h.t = (sample i).t) (hb : u ∈ Icc (6:ℝ) 6.307) :
    Charges h u (atGrid (-2898)) 0.124 0.000386 0.04332 0.05459 0.0074 := by
  obtain ⟨hx,fit,_,hk,_⟩ := frame_fit hi (capParameter 41 r)
  rw [← ht] at hx fit
  have hl : 0.308 ≤ (sample i).t := by
    norm_num [sample,probe,PanelCells.probe,block,Cell.t]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hb' : u ∈ Icc (6:ℝ) 6.31 := ⟨hb.1,by linarith only [hb.2]⟩
  have hch := PanelTree.charges (h := h) (E := 0.000386) hx fit hb' (by norm_num) (by norm_num)
    (by norm_num [hull,PanelTree.hull,box,frame,FixedBox.S])
    (hk.trans (by norm_num [box,frame,FixedBox.S])) (ht.symm ▸ hl)
    (by norm_num) (by norm_num [val,FixedBox.S]) mesh
  norm_num [val,FixedBox.S] at hch ⊢
  exact hch

/-- The stronger line estimate pays for the extra constant and linear
charges on the new interval. This recovers all existing signed row tests. -/
private lemma transfer (hs : Row Sharp.costs 41 ρ ρ 1.415 σ R) (hp : 0.8 ≤ σ) :
    Row costs 41 ρ ρ 1.415 σ R := by
  obtain ⟨a,b,c,d,e,f⟩ := hs
  refine ⟨a,b,c,d,?_,?_⟩
  · have ht := ChartRadiusBox.Box.tangent_le (by norm_num : (0:ℝ) ≤ 1.19) ((ρ+ρ)/2)
      (show ρ ∈ Icc ρ ρ from ⟨le_rfl,le_rfl⟩) (b₃ := 0.2657)
    norm_num [Sharp.costs,costs] at e ⊢
    norm_num at ht
    rw [max_eq_left ht] at e
    refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 41)) le_rfl)
    linarith only [e,hp,sq_nonneg (ρ-4.075)]
  · norm_num [Sharp.costs,costs] at f ⊢
    linarith only [f,hp,a]

lemma adaptive (hr : 0 ≤ ρ) (hu : ρ^2 ≤ 39) (hs : Row Sharp.costs 41 ρ ρ 1.415 σ R) :
    ∃ t, Row costs 41 ρ ρ 1.415 t R := by
  rcases le_total 0.8 σ with hh|hh
  · exact ⟨σ,transfer hs hh⟩
  have hp : 1.18 ≤ R := by
    have hz := hs.cost
    norm_num [Sharp.costs] at hz
    apply le_of_mul_le_mul_right _ (pow_pos hs.positive 2)
    nlinarith only [hz,mul_le_mul_of_nonneg_left hh hs.positive.le,hs.positive,hr]
  obtain ⟨a,b,c,d,e,f⟩ := transfer (Sharp.sharpRow hr hu) (by linarith only [hr])
  exact ⟨_,a,b,c,d,e,f.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))⟩

private lemma step (hi : i < 20) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (25/4))
    (ht : h.t = (sample i).t) (he : h.e = 0.00983) (hf : h.ref.fSq h.Δ ≤ 0.124)
    (hb : u ∈ Icc (6:ℝ) 6.307) (hr : 0 ≤ ρ) (hu : ρ^2 ≤ 39)
    (hs : Row Sharp.costs 41 ρ ρ 1.415 σ R) :
    ChartAssembly.Step h u ρ (2*cos r^2-1) R := by
  have hc := components hi (capParameter 41 r)
  rw [← he] at hc
  have hx : (hull i (capParameter 41 r)).Contains 41 h.t (capParameter 41 r) := by
    rw [ht]; exact (frame_fit hi _).1
  have hl : atGrid (-2898) ≤ 2*cos r^2-1 := by
    have h := hK.1
    norm_num [atGrid,capParameter] at h ⊢; linarith only [h]
  obtain ⟨_,hs'⟩ := adaptive hr hu hs
  exact ChartEarly.step hc hx hf hl (charges hi ht hb) ⟨le_rfl,le_rfl⟩ hs'

/-- The same initial certificate covers all means, including the
endpoints shared by two signed windows, for the full first quarter. -/
theorem first (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (25/4)) :
    ∃ h : Initial 41 r, h.gap ≤ 0.00135 ∧
      ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
        u ≤ 6.307 ∧ (capParameter 41 r ≤ 6.05 → u ≤ 6.105) ∧
        ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 →
          ChartAssembly.Radius h u ρ χ 1.18 ∧ ∀ x R : ℚ, Sharp.Adaptive.ok x R = true → (x:ℝ) ≤ ρ →
            ChartAssembly.Radius h u ρ χ R := by
  obtain ⟨i,hi,hk⟩ := locate hK
  obtain ⟨z,ht,he,hf,hg⟩ := initial hi hK hk
  have hw : z.gap ≤ 0.00135 := by
    refine hg.trans ?_
    unfold drift; split <;> norm_num [val,FixedBox.S]
  refine ⟨z,hw,?_⟩
  intro u hu
  have hb : u ∈ Icc (6:ℝ) 6.307 := ⟨by linarith only [hu.1,hK.1],by linarith only [hu.2,hK.2,hw]⟩
  refine ⟨hb.2,?_,?_⟩
  · intro h
    have h₀ : i ≤ 4 := by
      have h₁ := hk.1.trans h
      interval_cases i <;> first | decide | norm_num [endK,key] at h₁
    norm_num [drift,h₀,val,FixedBox.S] at hg
    linarith only [hg,h,hu.2]
  intro ρ χ hr hr'
  refine ⟨.initial (step hi hK ht he hf hb hr hr' (Sharp.sharpRow hr hr')),?_⟩
  intro x R h hx
  obtain ⟨_,hs⟩ := Sharp.Adaptive.row hr hr' h hx
  exact .initial (step hi hK ht he hf hb hr hr' hs)

end
end SphericalCovering.ChartEarly.Wide
