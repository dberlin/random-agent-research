module

public import ChartEarlySharpZeroData
public import ChartEarlyWidePower
public import ChartEarlySignedScale

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp.Ordinary
open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost ChartMiddle.Regular
open ChartMiddle.Coupled ChartQuotient ChartHighQuotient Finset
open ChartEarly.Signed.Window (normalized normalized_fits aModel aBall centerQ slopeQ)


def bank : Bank := fun m _ p => (ordinary m p).model
noncomputable def table : Table := fun m _ p => (ordinary m p).ball
lemma fits : Fits bank table := fun _ _ _ => Dyad.fits _

def seeds := [33,35,37,39,41].all fun m =>
  ChartHighRegular.accepts (normalized m false) (bank m false [])

def row := testRow bank aModel

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem seeds_ok : seeds = true := by
  apply List.all_eq_true.mpr
  intro m hm
  simp at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem rows_ok (t : ℕ) (ht : t < 8) : row t = true := by
  interval_cases t <;> decide +kernel

noncomputable section
variable {m d : ℕ} {p : Pattern} {a z c : ℝ} {F : Base} {v : Fin m → ℕ}

lemma verified (he : active (m+1) p) (hs : p.SortedGE) (hp : ∀ x ∈ p, 0 < x)
    {e : ℕ} (hm : e ∈ p) : Close (num table aBall m false p e) (Coupled.den aBall m)
      (table (m+1) false p) := by
  exact checked fits (Model.affine_at (rat_at centerQ) (rat_at slopeQ)) rows_ok he hs hp hm

def BaseRows := Seeds table

theorem octic (hz : |z| ≤ 1) (ha : aBall.Has z a) (h₀ : 0 ≤ a) (h₁ : a < 1)
    (hb : BaseRows F z a c) {v : Fin 41 → ℕ} (hs : Shape v p) (hp : p.SortedGE) (hd : p.sum = 8) :
    (table 41 false p).Has z (c*Moments.positive F (1-a) a v) := by
  exact checked_octic (by intro m p h h' h'' e he; exact verified h h' h'' he) hz ha h₀ h₁ hb hs hp hd

end
end SphericalCovering.ChartEarly.Sharp.Ordinary
