module

public import ChartEarlySignedMoments
public import ChartEarlySignedRegular

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Signed.Window
open ChartMiddle ChartAssembly ChartGaussian ChartConcentration Set Real

variable {r ρ u : ℝ}

def sample : Fin 4 ↪ Fin 41 := Fin.castLEEmb (by decide)

set_option maxHeartbeats 4000000 in
theorem pass : Cost.valid 41 6 62 0 hats row = true := by decide +kernel

theorem scalar : (row.band sample 6 62 0 hats).Scalar := by
  have hp : valid 41 (ChartMiddle.top 41 6) hats = true := by
    rw [show ChartMiddle.top 41 6 = top by norm_num [ChartMiddle.top,over,top]]
    exact checked
  refine ⟨?_,?_,?_,?_,le_rfl,rfl,interpolates (by decide) _ rfl rfl,support,
    fun _ hj => valid_sound hp hj,Cost.comparison pass (by decide) sample⟩
  all_goals norm_num [Cost.Data.band,Choice.band,Choice.input,row,ChartMiddle.top,over]

/-- Full drift and row coverage on the first post-join cap interval. The
same signed comparison holds uniformly, not merely at the panel center. -/
theorem first (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800))
    (hu : u ∈ Icc (capParameter 41 r) 6.057) (hρ : ρ ∈ Icc (0:ℝ) 0.1) :
    Shared 41 r u ρ (√(ρ^2/39)) 1.18 := by
  have hl : (6:ℝ) ≤ capParameter 41 r := (by norm_num : (6:ℝ) ≤ 2401/400).trans hK.1
  have hd : u ≤ capParameter 41 r + (41:ℕ)*(row.δ:ℝ) := by
    norm_num [row]; linarith only [hK.1,hu.2]
  refine ⟨row.band sample 6 62 0 hats,scalar,?_,?_,hd,ledger_checks accepted ⟨hK.1.trans hu.1,hu.2⟩ sample,
    ?_,?_,?_,?_⟩
  · exact_mod_cast hl
  · norm_num [Cost.Data.band,Choice.band,Choice.input,ChartMiddle.top,over]
    linarith only [hu.2]
  · norm_num [Cost.Data.band,Choice.band,row]
  · apply min_le_min
    · norm_num [Cost.Data.band,Choice.band,row]
    · exact ChartShared.entry (by decide) (by simpa using hl) hu.1 hd
  · change ρ ≤ edge 41 62 1
    refine hρ.2.trans ?_
    rw [edge,le_div_iff₀ (by positivity),Nat.cast_one,mul_one]
    exact le_sqrt_of_sq_le (by norm_num)
  · rw [sq_sqrt (by positivity)]
    have hh := pow_le_pow_left₀ hρ.1 hρ.2 2
    norm_num [Cost.Data.band,Choice.band]
    exact ⟨by positivity,by linarith only [hh]⟩

end SphericalCovering.ChartEarly.Signed.Window
