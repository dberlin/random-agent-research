module

public import ChartEarlySignedAnchorChecks
public import ChartEarlySignedPower
public import ChartEarlyRaisedPanel
import all ChartEarlySignedAnchors

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartMiddle.Cost
open ChartEarly.Concentration.Jet (Anchors encloses encloses_sound)

/-- One transverse panel uses 19 off-center evaluations of the same trunk.
The last five nodes are computed radially, not stored here. -/
structure Pack where
  K : ℚ
  lower : 1 < K
  upper : K < 41
  index : ℕ → ℕ
  anchors : ℕ → Anchors
  samples : ℕ → Pattern → List (ℕ × ℕ)

namespace Pack
variable (d : Pack)

def bank (j : ℕ) : Raised.Bank := fun m p =>
  let a := (d.samples m p)[j-1]?.getD (0,0)
  ⟨a.1/2^112,a.2/2^112⟩

def knot := RaisedPanel.knot d.K

theorem knot_pos {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 19) :
    0 < (d.knot j).1 ∧ 0 < (d.knot j).2 := RaisedPanel.knot_pos d.lower d.upper hj hu

def corr (j : ℕ) := (d.knot j).2 / ((d.knot j).1+(d.knot j).2)
def t (j : ℕ) := (d.corr j-center 365 (d.index j))/radius 365 (center 365 (d.index j))
def mass (j m : ℕ) := ChartHighAnchor.decode (d.anchors j) (m-33)

def check (j : ℕ) :=
  decide (19 ≤ d.index j ∧ d.index j ≤ 25 ∧ 0 ≤ d.t j ∧ d.t j ≤ 27/100) &&
    [33,35,37,39,41].all fun m => encloses (Raised.propagated (d.index j) (d.t j) m) (d.mass j m)

noncomputable section

def atPanel (j : ℕ) := panel 365 104 (center 365 (d.index j))

/-- An evaluation may lie past the last admissible *center*. Keep the
original certified panel and put the offset in the mass entry itself. -/
theorem evaluate {j : ℕ} (h : Raised.Trunk19) (ok : d.check j = true) :
    ∃ s, Chain 41 (d.atPanel j s) ∧ |(d.t j:ℝ)| < 1 ∧
      (d.corr j:ℝ) = (d.atPanel j s).c + (d.atPanel j s).r * d.t j ∧
      ∀ m, Active 41 m → 33 ≤ m → Covers ((d.atPanel j s).eval false m (d.t j)) (d.mass j m).span := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hi,hi',hz,hz'⟩,ht⟩ := ok
  obtain ⟨s,hs,he⟩ := Raised.ready h Raised.checked hi hi'
  have hn : Root 365 := ⟨by decide,by decide⟩
  have hr := radius_pos hn (center_bounds hn hi').1
  have hc : d.corr j = center 365 (d.index j)+radius 365 (center 365 (d.index j))*d.t j := by
    rw [t,mul_div_cancel₀ _ hr.ne',add_sub_cancel]
  refine ⟨s,hs,?_,?_,?_⟩
  · rw [abs_of_nonneg (Rat.cast_nonneg.mpr hz)]
    exact_mod_cast (hz'.trans_lt (by norm_num : (27/100:ℚ) < 1))
  · rw [hc,Rat.cast_add,Rat.cast_mul]; rfl
  intro m hm hl
  have hv := encloses_sound (List.all_eq_true.mp ht m (by simp; unfold Active at hm; omega))
  let a := column 365 104 (center 365 (d.index j)) (s false) m
  have hw : Covers ((d.atPanel j s).eval false m (d.t j))
      (move 365 104 (center 365 (d.index j)) s (d.t j) false m).span :=
    shift_covers (fun k _ => data_map a.jet a.max k) rfl hz hz'
  unfold move at hw
  rw [he] at hw
  exact ⟨hv.1.trans hw.1,hw.2.trans hv.2⟩

end
end Pack
end SphericalCovering.ChartEarly.Signed
