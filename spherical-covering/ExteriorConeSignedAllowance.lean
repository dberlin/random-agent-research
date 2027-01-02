module

public import ExteriorConeSignedControl

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedOutputs
open Set

/-- Price perturbation budget from uniform second and first differences. -/
def da (b : Strip) (N₂ Y₂ M₂ N₁ : ℝ) : ℝ :=
  (Left.dhShift b:ℝ)*(N₂ + 2.45*Y₂) + 0.00001*M₂ +
    ((Left.dcShift b:ℝ)+0.00001)*2.45*N₁

/-- The mass first difference can use a sharper bound specific to this half. -/
def dj (b : Strip) (M₁ Y₁ N₀ : ℝ) : ℝ :=
  0.005*M₁ + (Left.dcShift b:ℝ)*2.45*(Y₁ + 0.33*N₀)

variable {R T τ x : ℝ} {M N Y₁ : ℝ → ℝ}

private lemma product {c r z Z : ℝ} (hc : c ∈ Icc (0:ℝ) r) (hz : |z| ≤ Z) :
    |c*z| ≤ r*Z := by
  rw [abs_mul, abs_of_nonneg hc.1]
  exact mul_le_mul hc.2 hz (abs_nonneg _) (hc.1.trans hc.2)

private lemma dc_nonneg (b : Strip) : 0 ≤ (Left.dcShift b:ℝ) := by
  cases b <;> norm_num [Left.dcShift]

/-- `em` is signed in the actual loss; the uniform budget needs no sign
assumption on the decoded mass curvature. -/
theorem grouped_loss_le (b : Strip) (positive : Bool) (U B C LG : ℝ → ℝ)
    (hR : R ∈ Icc (0:ℝ) 2.45) (hT : T ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) 1)
    {N₂ Y₂ M₂ N₁ : ℝ}
    (hN₂ : |(hermite ((R-1/R)*T/(1-τ)) x N).d| ≤ N₂)
    (hY₂ : |(hermite ((R-1/R)*T/(1-τ)) x Y₁).d| ≤ Y₂)
    (hM₂ : |(hermite ((R-1/R)*T/(1-τ)) x M).d| ≤ M₂)
    (hN₁ : |Hermite.first ((R-1/R)*T/(1-τ)) x (hermite ((R-1/R)*T/(1-τ)) x N)| ≤ N₁) :
    (grouped b R τ T x positive U B C M N LG Y₁).loss ≤ da b N₂ Y₂ M₂ N₁ := by
  have hh : 0 ≤ (Left.dhShift b:ℝ) := by cases b <;> norm_num [Left.dhShift]
  have hc : 0 ≤ (Left.dcShift b:ℝ)+0.00001 := add_nonneg (dc_nonneg b) (by norm_num)
  have hr : (1-τ)*R ∈ Icc (0:ℝ) 2.45 :=
    ⟨mul_nonneg (sub_nonneg.mpr hτ.2) hR.1,
      (mul_le_of_le_one_left hR.1 (sub_le_self _ hτ.1)).trans hR.2⟩
  have hn := product hT hN₂
  rw [one_mul] at hn
  unfold loss grouped da
  dsimp only
  rw [abs_mul, abs_of_nonneg hh, abs_mul, abs_of_nonneg hc, mul_assoc _ 2.45 N₁]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hn (product hr hY₂))) hh)
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM₂) (by norm_num)))
    (mul_le_mul_of_nonneg_left (product hR hN₁) hc)

theorem grouped_charge_le (b : Strip) (positive : Bool) (U B C LG : ℝ → ℝ)
    (hR : R ∈ Icc (0:ℝ) 2.45) {M₁ Y₁' N₀ : ℝ}
    (hM₁ : |Hermite.first ((R-1/R)*T/(1-τ)) x (hermite ((R-1/R)*T/(1-τ)) x M)| ≤ M₁)
    (hY₁ : |Hermite.first ((R-1/R)*T/(1-τ)) x (hermite ((R-1/R)*T/(1-τ)) x Y₁)| ≤ Y₁')
    (hN₀ : |N x| ≤ N₀) :
    (grouped b R τ T x positive U B C M N LG Y₁).charge ≤ dj b M₁ Y₁' N₀ := by
  have hθ : b.b.theta ∈ Icc (0:ℝ) 0.33 := by cases b <;> norm_num [Strip.b]
  have hc := dc_nonneg b
  unfold charge grouped dj
  dsimp only
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.005), abs_mul, abs_of_nonneg hc,
    mul_assoc _ 2.45]
  exact add_le_add (mul_le_mul_of_nonneg_left hM₁ (by norm_num))
    (mul_le_mul_of_nonneg_left
      (product hR ((abs_add_le _ _).trans (add_le_add hY₁ (product hθ hN₀)))) hc)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedOutputs
