module

public import ChartEarlyQuarterCells
public import ChartEarlyQuarterMesh
public import ChartEarlyQuarterChecks1
public import ChartEarlyPanelTree
public import ChartEarlyRadiusPanel

@[expose] public section
namespace SphericalCovering.ChartEarly.Quarter
open Real Set ChartConcentration ChartFixed ChartQuotient.Input ChartHighTree ChartGaussian.TestData
open ChartDerivBox ChartAdaptive ChartMesh ChartProjection Concentration ChartGaussian.Direct
open RadiusPanel (quarter)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {i : ℕ}
lemma frame_ok (hi : i < 20) : PanelTree.testsFrame block frame 1185000000000 i = true := by
  interval_cases i <;> decide +kernel

noncomputable section
variable {r u ρ χ : ℝ} {h : Initial 41 r}

def hull := PanelTree.hull block frame

private lemma frame_fit (hi : i < 20) (K : ℝ) :
    (hull i K).Contains 41 (sample i).t K ∧
    ChartHighTree.Fits frame (hull i K) (band 41 (25/4) 6.565) (sample i).t (sample i).t ∧
    (box frame.ref.k₁).lo ≤ (hull i K).k₁.lo ∧ (hull i K).k₁.hi ≤ (box frame.ref.k₁).hi ∧
    (box frame.ref.line).lo ≤ (hull i K).line.lo ∧ (hull i K).line.hi ≤ (box frame.ref.line).hi ∧
    (box frame.ell).lo ≤ (hull i K).ell.lo ∧
    1.185*(hull i K).k₁.hi ≤ (hull i K).line.lo*(hull i K).ell.lo := by
  rw [show (1.185:ℝ) = val 1185000000000 by norm_num [val,FixedBox.S]]
  apply PanelTree.frame_fit (pass hi) (frame_ok hi)
  · norm_num [frame,box,FixedBox.S]
  · constructor <;> norm_num [FixedBox.Contains,frame,band,FixedBox.S,ChartRefine.mu]
  · norm_num [frame,grid,Cell.t,PanelCells.sample,PanelCells.probe,block]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  · norm_num [frame,grid,Cell.t,PanelCells.sample,PanelCells.probe,block]
    linarith only [show (i:ℝ) ≤ 19 by exact_mod_cast (show i ≤ 19 by omega)]

lemma components (hi : i < 20) (K : ℝ) :
    Components 41 (hull i K) quarter.costs 0.00967 0.000397 0.04277 0.05420 0.00733 := by
  obtain ⟨hx,_,hk,_,hl,hl',he,hr⟩ := frame_fit hi K
  norm_num [box,frame,FixedBox.S] at hk hl hl' he
  have hp : 0 < (hull i K).k₁.lo := by linarith only [hk]
  have hu : 0 < (hull i K).k₁.hi := hp.trans_le (hx.k₁.1.trans hx.k₁.2)
  have hs : 0.05290 ≤ √(hull i K).k₁.lo := le_sqrt_of_sq_le (by linarith only [hk])
  have hv : nu 41 ≤ 1.397 := by rw [nu,sqrt_le_iff]; norm_num
  have hv' : (hull i K).line.hi ≤ 0.058071 := by linarith only [hl']
  have hL : nu 41*(hull i K).line.hi ≤ 1.397*0.058071 :=
    (mul_le_mul_of_nonneg_left hv' (nu_nonneg _)).trans (mul_le_mul_of_nonneg_right hv (by norm_num))
  refine ⟨hp,by linarith only [hl],by linarith only [he],by norm_num [quarter,RadiusPanel.Coeff.costs],
    ?_,?_,?_,?_,?_,?_⟩
  all_goals rw [div_le_iff₀ (by positivity)]
  all_goals norm_num [quarter,RadiusPanel.Coeff.costs]
  all_goals linarith only [hk,hr,hs,hv,hL]

lemma charges (hi : i < 20) (ht : h.t = (sample i).t) (hb : u ∈ Icc (25/4:ℝ) 6.565) :
    Charges h u (atGrid (-2898)) 0.130 0.000397 0.04277 0.05420 0.00733 := by
  obtain ⟨hx,fit,_,hk,_⟩ := frame_fit hi (capParameter 41 r)
  rw [← ht] at hx fit
  have hl : 0.308 ≤ (sample i).t := by
    norm_num [sample,PanelCells.sample,PanelCells.probe,block,Cell.t]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hch := PanelTree.charges (h := h) (E := 0.000397) hx fit hb (by norm_num) (by norm_num)
    (by norm_num [hull,PanelTree.hull,box,frame,FixedBox.S])
    (hk.trans (by norm_num [box,frame,FixedBox.S])) (ht.symm ▸ hl)
    (by norm_num) (by norm_num [val,FixedBox.S]) mesh
  norm_num [val,FixedBox.S] at hch ⊢
  exact hch

theorem first (hK : capParameter 41 r ∈ Icc (25/4:ℝ) (13/2)) :
    ∃ h : Initial 41 r, h.gap ≤ 0.00158 ∧
      ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
        u ≤ 6.565 ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 →
          ChartAssembly.Radius h u ρ χ 1.18 ∧ ∀ x R : ℚ, quarter.ok x R = true → (x:ℝ) ≤ ρ →
            ChartAssembly.Radius h u ρ χ R := by
  obtain ⟨i,hi,hk⟩ := locate hK
  obtain ⟨z,ht,he,hf,hg⟩ := initial checks1 hi hK hk
  refine ⟨z,hg,?_⟩
  intro u hu
  have hb : u ∈ Icc (25/4:ℝ) 6.565 := ⟨hK.1.trans hu.1,by linarith only [hu.2,hK.2,hg]⟩
  refine ⟨hb.2,?_⟩
  intro ρ χ hr hr'
  have hc := components hi (capParameter 41 r)
  rw [← he] at hc
  have hx := (frame_fit hi (capParameter 41 r)).1
  rw [← ht] at hx
  have hl : atGrid (-2898) ≤ 2*cos r^2-1 := by
    have h := hK.1
    norm_num [atGrid,capParameter] at h ⊢; linarith only [h]
  have ha (x R : ℚ) (hv : quarter.ok x R = true) (hh : (x:ℝ) ≤ ρ) :
      ChartAssembly.Radius z u ρ χ R :=
    RadiusPanel.radius (h := z) hc hx hf hl (charges hi ht hb) hr hr' hv hh
  refine ⟨?_,ha⟩
  rw [show (1.18:ℝ) = ((59/50:ℚ):ℝ) by norm_num]
  exact ha 0 (59/50) RadiusPanel.quarter_base (by simpa using hr)

theorem cut {ε D P l cap : ℝ} (hk : 25/4 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.565) (hc : 0 ≤ χ) (he : 0 < ε)
    (hf : Rect.Feasible 41 D P ρ)
    (hp : P ≤ 2 * max (Rect.cut 41 χ ε (1-(u-1)/40))
      (Rect.cut 41 χ ε (2*(1-cos r^2)-(1-(u-1)/40))) ^ 2)
    (hl : l ≤ D) (hlt : 1 < l) (hcap : 0 ≤ cap) (hs : (7/8)^2 ≤ (l-1)*cap^2) : ε ≤ cap :=
  RadiusPanel.cut hk hu (by linarith only [hu.2]) (by norm_num) (by norm_num)
    hc he hf hp hl hlt hcap hs

end
end SphericalCovering.ChartEarly.Quarter
