module

public import ExteriorConeSignedAllowance
public import ExteriorConeMiddleChart
import all ExteriorConeSignedAllowance

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedOutputs
open Set

def highQ : Strip → ℚ
  | .first => 1.415
  | .second => 2
  | .third => 2.45

def thetaQ : Strip → ℚ
  | .first => 0.33
  | _ => 0.22

/-- Exact strip-specific price budget for the supplied uniform bounds. -/
def daSharp (b : Strip) : ℚ :=
  Left.dhShift b*(152 + highQ b*438) + 0.00001*138 +
    (Left.dcShift b + 0.00001)*highQ b*97

/-- Only the mass first difference needs a half-specific bound. -/
def djSharp (b : Strip) (D1M : ℚ) : ℚ :=
  0.005*D1M + Left.dcShift b*highQ b*(255 + thetaQ b*38)

lemma daSharp_eq (b : Strip) : (daSharp b:ℝ) =
    (Left.dhShift b:ℝ)*(152 + Middle.high b*438) + 0.00001*138 +
      ((Left.dcShift b:ℝ)+0.00001)*Middle.high b*97 := by
  cases b <;> norm_num [daSharp, highQ, Middle.high, Left.dhShift, Left.dcShift]

lemma djSharp_eq (b : Strip) (D1M : ℚ) : (djSharp b D1M:ℝ) =
    0.005*(D1M:ℝ) + (Left.dcShift b:ℝ)*Middle.high b*(255 + b.b.theta*38) := by
  cases b <;> norm_num [djSharp, highQ, thetaQ, Middle.high, Strip.b, Left.dcShift]

variable {R T τ x : ℝ} {M N Y₁ : ℝ → ℝ}

local notation "a₀" => (R-1/R)*T/(1-τ)

theorem grouped_loss_le_sharp (b : Strip) (positive : Bool) (U B C LG : ℝ → ℝ)
    (hR : R ∈ Icc (0:ℝ) (Middle.high b)) (hT : T ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) 1)
    (hN₂ : |(hermite a₀ x N).d| ≤ 152) (hY₂ : |(hermite a₀ x Y₁).d| ≤ 438)
    (hM₂ : |(hermite a₀ x M).d| ≤ 138) (hN₁ : |Hermite.first a₀ x (hermite a₀ x N)| ≤ 97) :
    (grouped b R τ T x positive U B C M N LG Y₁).loss ≤ (daSharp b:ℝ) := by
  have hh : 0 ≤ (Left.dhShift b:ℝ) := by cases b <;> norm_num [Left.dhShift]
  have hc : 0 ≤ (Left.dcShift b:ℝ)+0.00001 := add_nonneg (dc_nonneg b) (by norm_num)
  have hr : (1-τ)*R ∈ Icc (0:ℝ) (Middle.high b) :=
    ⟨mul_nonneg (sub_nonneg.mpr hτ.2) hR.1,
      (mul_le_of_le_one_left hR.1 (sub_le_self _ hτ.1)).trans hR.2⟩
  have hn := product hT hN₂
  rw [one_mul] at hn
  unfold loss grouped
  dsimp only
  rw [daSharp_eq, abs_mul, abs_of_nonneg hh, abs_mul, abs_of_nonneg hc,
    mul_assoc _ (Middle.high b) 97]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hn (product hr hY₂))) hh)
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM₂) (by norm_num)))
    (mul_le_mul_of_nonneg_left (product hR hN₁) hc)

theorem grouped_charge_le_sharp (b : Strip) (positive : Bool) (U B C LG : ℝ → ℝ)
    (hR : R ∈ Icc (0:ℝ) (Middle.high b)) {D1M : ℚ}
    (hM₁ : |Hermite.first a₀ x (hermite a₀ x M)| ≤ (D1M:ℝ))
    (hY₁ : |Hermite.first a₀ x (hermite a₀ x Y₁)| ≤ 255) (hN₀ : |N x| ≤ 38) :
    (grouped b R τ T x positive U B C M N LG Y₁).charge ≤ (djSharp b D1M:ℝ) := by
  have hθ : b.b.theta ∈ Icc (0:ℝ) b.b.theta := by cases b <;> norm_num [Strip.b]
  have hc := dc_nonneg b
  unfold charge grouped
  dsimp only
  rw [djSharp_eq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.005), abs_mul,
    abs_of_nonneg hc, mul_assoc _ (Middle.high b)]
  exact add_le_add (mul_le_mul_of_nonneg_left hM₁ (by norm_num))
    (mul_le_mul_of_nonneg_left
      (product hR ((abs_add_le _ _).trans (add_le_add hY₁ (product hθ hN₀)))) hc)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedOutputs
