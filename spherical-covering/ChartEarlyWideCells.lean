module

public import ChartEarlyPanelCells

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide
open Real Set ChartConcentration ChartFixed Concentration
open FixedBox (nat point nat_at point_at)

/-- Integer knots at units of 1/2000. The nearest reference changes
slightly before its nominal cap parameter because of the price slope. -/
def key : ℕ → ℕ
  | 0 => 12005
  | i+1 => min 12500 (11988+26*(i+1))

def drift (i : ℕ) : ℤ := if i ≤ 4 then 1325000000 else 1350000000

def block : PanelCells.Block := ⟨617,key,drift,122500000000,9830000000⟩

def amount (k : ℕ) : ℤ := PanelCells.amount k
def probe (i k : ℕ) : Cell := PanelCells.probe block i k
def sample (i : ℕ) := probe i (key i)
def tests (i : ℕ) := PanelCells.tests block i

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem pass {i : ℕ} (hi : i < 20) : tests i = true := by
  interval_cases i <;> decide +kernel

noncomputable section
variable {i : ℕ} {r K : ℝ}

def endK (i : ℕ) := (key i:ℝ)/2000

lemma locate (hk : K ∈ Icc (2401/400:ℝ) (25/4)) :
    ∃ i < 20, K ∈ Icc (endK i) (endK (i+1)) := by
  have h : K ≤ endK 20 := hk.2.trans (by norm_num [endK,key])
  have aux (j : ℕ) (hj : K ≤ endK (j+1)) : ∃ i < j+1, K ∈ Icc (endK i) (endK (i+1)) := by
    induction j with
    | zero => exact ⟨0,by decide,le_trans (by norm_num [endK,key]) hk.1,hj⟩
    | succ j ih =>
      rcases le_total K (endK (j+1)) with h|h
      · obtain ⟨i,hi,he⟩ := ih h
        exact ⟨i,by omega,he⟩
      exact ⟨j+1,by omega,h,hj⟩
  exact aux 19 h

lemma valid_site (hi : i < 20) : valid 41 2000 (sample i).site = true :=
  PanelCells.valid_site (b := block) (i := i) (pass hi)

lemma site_inside (hi : i < 20) : (sample i).t ∈ Ico (0:ℝ) 1 :=
  PanelCells.site_inside (b := block) (i := i) (pass hi)

structure Inputs (p : Cell) : Prop where
  h : (p.h 41).Contains (exitH 40 p.t)
  H : (p.H 41).Contains (exitH 41 p.t)
  c : p.c.Contains p.t
  ell : (p.ell 41).Contains (exitEll 41 p.t)
  slope : (p.slope 41).Contains (exitSlope 41 p.t)
  C : (p.C 41).Contains (multiplier 41 p.t)
  tail : (p.tail 41).Contains ((exitPsi 41 p.t)⁻¹)

lemma inputs (hi : i < 20) : Inputs (sample i) := by
  obtain ⟨hh,hH,hc,he,hs,hm,hp⟩ := PanelCells.inputs (b := block) (i := i) (pass hi)
  exact ⟨hh,hH,hc,he,hs,hm,hp⟩

lemma keys (hi : i < 20) : 6 ≤ endK i ∧ endK i < endK (i+1) := by
  interval_cases i <;> norm_num [endK,key]

theorem initial (hi : i < 20) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (25/4))
    (hk : capParameter 41 r ∈ Icc (endK i) (endK (i+1))) :
    ∃ z : Initial 41 r, z.t = (sample i).t ∧ z.e = 0.00983 ∧
      z.ref.fSq z.Δ ≤ 0.124 ∧ z.gap ≤ val (drift i) := by
  have h := PanelCells.initial (M := 0.124) (b := block) (i := i) (pass hi)
    (keys hi).1 (keys hi).2 (price hK)
    (by norm_num [block,val,FixedBox.S]) (by norm_num) (by norm_num [block,val,FixedBox.S]) hk
  norm_num [sample,probe,PanelCells.sample,block,val,FixedBox.S] at h ⊢
  exact h

end
end SphericalCovering.ChartEarly.Wide
