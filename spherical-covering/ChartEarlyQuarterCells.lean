module

public import ChartEarlyPanelCells
public import ChartEarlyQuarterPrice

@[expose] public section
namespace SphericalCovering.ChartEarly.Quarter
open Real Set ChartConcentration Concentration

def key : ℕ → ℕ
  | 0 => 12500
  | i+1 => min 13000 (12489+533*(i+1)/20)

def block : PanelCells.Block := ⟨636,key,fun _ => 1580000000,128000000000,9670000000⟩
def sample := PanelCells.sample block

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem pass {i : ℕ} (hi : i < 20) : PanelCells.tests block i = true := by
  interval_cases i <;> decide +kernel

noncomputable section
variable {i : ℕ} {K r : ℝ}

def endK := PanelCells.endK block

lemma locate (hk : K ∈ Icc (25/4:ℝ) (13/2)) :
    ∃ i < 20, K ∈ Icc (endK i) (endK (i+1)) := by
  have h : K ≤ endK 20 := hk.2.trans (by norm_num [endK,PanelCells.endK,block,key])
  have aux (j : ℕ) (hj : K ≤ endK (j+1)) : ∃ i < j+1, K ∈ Icc (endK i) (endK (i+1)) := by
    induction j with
    | zero => exact ⟨0,by decide,le_trans (by norm_num [endK,PanelCells.endK,block,key]) hk.1,hj⟩
    | succ j ih =>
      rcases le_total K (endK (j+1)) with h|h
      · obtain ⟨i,hi,he⟩ := ih h
        exact ⟨i,by omega,he⟩
      exact ⟨j+1,by omega,h,hj⟩
  exact aux 19 h

lemma keys (hi : i < 20) : 6 ≤ endK i ∧ endK i < endK (i+1) := by
  interval_cases i <;> norm_num [endK,PanelCells.endK,block,key]

theorem initial (ok : MeanWindow.Accepted (window 1)) (hi : i < 20)
    (hK : capParameter 41 r ∈ Icc (25/4:ℝ) (13/2))
    (hk : capParameter 41 r ∈ Icc (endK i) (endK (i+1))) :
    ∃ z : Initial 41 r, z.t = (sample i).t ∧ z.e = 0.00967 ∧
      z.ref.fSq z.Δ ≤ 0.130 ∧ z.gap ≤ 0.00158 := by
  have h := PanelCells.initial (M := 0.130) (pass hi) (keys hi).1 (keys hi).2 (price ok hK)
    (by norm_num [block,val,FixedBox.S]) (by norm_num) (by norm_num [block,val,FixedBox.S]) hk
  norm_num [sample,block,val,FixedBox.S] at h ⊢
  exact h

end
end SphericalCovering.ChartEarly.Quarter
