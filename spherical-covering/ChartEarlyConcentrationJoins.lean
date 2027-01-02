module

public import ChartEarlyConcentrationPrice
public import ChartMiddleRegularData

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartMiddle.Regular ChartConcentration Jet End

abbrev evenEndpoint := endpoint 364 89 (load q18 n18)

theorem even_chain {n : ℕ} (h : rangeTest 364 n = true) :
    Chain 46 (panel 364 89 (End.target n) (evenEndpoint n)) :=
  endpoint_chain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ stage18 h

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem price42 : regularPrice 42 (4803/800) ≤ 17904/10 := by
  exact End.price (lo := 411800980) (hi := 737278252107) (by decide) ⟨by decide,by decide⟩
    (even_chain (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide) (by norm_num) (by norm_num)

theorem price43 : regularPrice 43 (4803/800) ≤ 18252/10 := by
  exact End.price (lo := 103565204) (hi := 189026236072) (by decide) ⟨by decide,by decide⟩
    (odd_chain (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide) (by norm_num) (by norm_num)

theorem price44 : regularPrice 44 (4803/800) ≤ 18601/10 := by
  exact End.price (lo := 26040349) (hi := 48437098311) (by decide) ⟨by decide,by decide⟩
    (even_chain (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide) (by norm_num) (by norm_num)

theorem price45 : regularPrice 45 (4803/800) ≤ 18951/10 := by
  exact End.price (lo := 6546258) (hi := 12405379584) (by decide) ⟨by decide,by decide⟩
    (odd_chain (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide) (by norm_num) (by norm_num)

def site : ℕ → ℕ
  | 41 => 617
  | 42 => 609
  | 43 => 601
  | 44 => 594
  | _ => 587

def tenths : ℕ → ℕ
  | 41 => 17557
  | 42 => 17904
  | 43 => 18252
  | 44 => 18601
  | _ => 18951

open FixedBox in
def cell (n : ℕ) : Cell :=
  ⟨site n,2401*S/400,tenths n*S/10,153000000000,11000000000,1700000000⟩

/-- Simultaneous actual endpoint and exit certificates, before specialization
at the cap parameter. -/
theorem join_data {n : ℕ} (hn : 41 ≤ n) (hu : n ≤ 45) :
    (cell n).pass n = true ∧ regularPrice n (4803/800) ≤ val (cell n).price := by
  interval_cases n
  · refine ⟨by decide +kernel,?_⟩; norm_num [cell,tenths,val,FixedBox.S]; exact price41
  · refine ⟨by decide +kernel,?_⟩
    norm_num [cell,tenths,val,FixedBox.S]; linarith only [price42]
  · refine ⟨by decide +kernel,?_⟩
    norm_num [cell,tenths,val,FixedBox.S]; linarith only [price43]
  · refine ⟨by decide +kernel,?_⟩; norm_num [cell,tenths,val,FixedBox.S]; exact price44
  · refine ⟨by decide +kernel,?_⟩; norm_num [cell,tenths,val,FixedBox.S]; exact price45

/-- Unconditional concentration across the first positive-length band past
`400 K = 2401`, simultaneously in all five low dimensions. -/
theorem joins {n : ℕ} {r : ℝ} (hn : 41 ≤ n) (hu : n ≤ 45)
    (hK : capParameter n r ∈ Set.Icc (2401/400:ℝ) (4803/800)) :
    ∃ z : Initial n r, z.t = site n/2000 ∧ z.Δ = 153/1000 ∧ z.e = 11/1000 ∧
      z.ref.fSq z.Δ ≤ 153/500 ∧ z.gap ≤ 17/10000 := by
  obtain ⟨hs,hq⟩ := join_data hn hu
  have hd : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hp := (regularPrice_strictMonoOn (by omega : 3 ≤ n)).monotoneOn
    (show capParameter n r ∈ Set.Ioo (0:ℝ) n from
      ⟨by linarith only [hK.1],by linarith only [hK.2,hd]⟩)
    (show 4803/800 ∈ Set.Ioo (0:ℝ) n from ⟨by norm_num,by linarith only [hd]⟩) hK.2
  have hl : val (cell n).K ≤ capParameter n r := by
    norm_num [val,cell,FixedBox.S]; exact hK.1
  simpa only [show (cell n).t = site n/2000 from rfl,
    show val (cell n).delta = 153/1000 by norm_num [val,cell,FixedBox.S],
    show val (cell n).error = 11/1000 by norm_num [val,cell,FixedBox.S],
    show val (cell n).drift = 17/10000 by norm_num [val,cell,FixedBox.S],
    show (2:ℝ)*(153/1000) = 153/500 by norm_num] using initial hs hl (hp.trans hq)

end SphericalCovering.ChartEarly.Concentration
