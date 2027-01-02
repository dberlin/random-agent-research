module

public import ExteriorConeBankCompact
public import ExteriorConeSignedReduction

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Real Set

/-- Radius endpoints in thousandths; the first two strips overlap. -/
def low : Strip → ℝ
  | .first => 1
  | .second => 1.410
  | .third => 2

def high : Strip → ℝ
  | .first => 1.415
  | .second => 2
  | .third => 2.450

def lo (s : Strip) (side : Bool) := if side then 0 else left s
def hi (s : Strip) (side : Bool) := if side then rightCut s else 0

def affine (l h z : ℝ) := (l+h)/2 + (h-l)/2*z

/-- The reciprocal coordinate is normalized globally, before the strip-specific
change of variable for the calibrated fields. -/
structure Chart (s : Strip) (side : Bool) (R τ T x : ℝ) (p : Tensor.Point) : Prop where
  radius : R = affine (low s) (high s) (2*p.R.val-1)
  reciprocal : τ = affine 0 (1/41) (2*p.t.val-1)
  tilt : T = p.T.val
  argument : x = affine (lo s side) (hi s side) (2*p.x.val-1)

variable {s : Strip} {n : ℕ} {K T x : ℝ} {side : Bool}

lemma exists_chart (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left s) (rightCut s)) (hside : side = true ↔ 0 ≤ x) :
    ∃ p : Tensor.Point, Chart s side (√K) (1/n) T x p := by
  have hR := abs_le.mp (coords hs).1
  have hr : (xCoord s (√K)+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have ht : 41/(n:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hs.1⟩
  have hb : x ∈ Icc (lo s side) (hi s side) := by
    cases side with
    | true => exact ⟨hside.mp rfl,hx.2⟩
    | false => exact ⟨hx.1,le_of_not_ge (fun h => Bool.false_ne_true (hside.mpr h))⟩
  have hl : 0 < hi s side - lo s side := by
    cases s <;> cases side <;> norm_num [hi,lo,rightCut,left]
  have hz : (x-lo s side)/(hi s side-lo s side) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hb.1) hl.le,(div_le_one hl).mpr (by linarith only [hb.2])⟩
  refine ⟨⟨⟨_,hr⟩,⟨_,ht⟩,⟨_,hT⟩,⟨_,hz⟩⟩, ?_, ?_, rfl, ?_⟩
  · cases s <;> simp only [low,high,xCoord,affine] <;> ring
  · simp only [affine]; ring
  · simp only [affine]
    field_simp
    ring

lemma Chart.normalized {R τ : ℝ} {p : Tensor.Point} (h : Chart s side R τ T x p) :
    xCoord s R = 2*p.R.val-1 ∧ 82*τ-1 = 2*p.t.val-1 ∧ 2*T-1 = 2*p.T.val-1 ∧
    (x-0.5)/2.75 = (2*(hi s side + lo s side - 1)/11) +
      (2*(hi s side - lo s side)/11)*(2*p.x.val-1) := by
  rw [h.radius,h.reciprocal,h.tilt,h.argument]
  refine ⟨?_,?_,rfl,?_⟩
  · cases s <;> simp only [low,high,xCoord,affine] <;> ring
  · unfold affine; ring
  · unfold affine; ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
