module

public import SignedCentroid

@[expose] public section

/-! # The one-coordinate centroid estimate on the unit sphere -/
noncomputable section
namespace SphericalCovering.ChartCentroid
open Module MeasureTheory AngularLoss SignedCentroid
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- Cauchy for the first and third moments of the normalized radius.
We integrate `R (1 - E[R] R)² ≥ 0`, so no square-root moments are needed. -/
theorem radialScale_sq (hn : 0 < (n:ℝ)) : (n:ℝ)/(n+1) ≤ radialScale n ^ 2 := by
  have hm : Signed (gram (0 : Operator (Fin n)) 1 0) 1 := regular_signed zero_le_one (by simp)
  let R := radialFactor (0 : Operator (Fin n)) 1 0 1
  let ρ := AngularLoss.density (gram (0 : Operator (Fin n)) 1 0) 1
  have h := density_law hm (gram_continuous 0 1 0) zero_lt_one (by simpa using hn) 0
  obtain ⟨hi,hv⟩ := radialFactor_mean hm hn zero_lt_one
  obtain ⟨hi₃,hv₃⟩ := radial_third hm hn zero_lt_one
  have h₂ := radial_second hm hn zero_lt_one (F := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ _ _ => rfl) (by simpa only [one_mul] using h.finite)
  simp only [one_mul,h.prob] at h₂
  obtain ⟨hi₂,hv₂⟩ := h₂
  let A := radialScale n
  have hl := integral_mono (hi₂.const_mul (2*A)) (hi.add (hi₃.const_mul (A^2))) (fun x => by
    change 2*A*(R x^2*ρ x) ≤ R x*ρ x + A^2*(R x^2*(R x*ρ x))
    linarith only [mul_nonneg (sq_nonneg (1-A*R x))
      (show 0 ≤ R x * ρ x from mul_nonneg (Real.sqrt_nonneg _) (h.pos x).le)])
  simp only [Pi.add_apply] at hl
  rw [integral_const_mul,integral_add hi (hi₃.const_mul _),integral_const_mul,hv,hv₂] at hl
  have hp : 0 < A := pos_of_mul_pos_right ((by positivity : 0 < 2*(n:ℝ)).trans_le
    (radial_lower hn)) (by positivity)
  have hcs : 1 ≤ A*(∫ x, R x^2*(R x*ρ x) ∂orthant (Fin n)) := by
    apply le_of_mul_le_mul_left _ hp
    unfold A R ρ at *
    linarith only [hl]
  rw [div_le_iff₀ (by positivity)]
  change n * (∫ x, R x ^ 2 * (R x * ρ x) ∂orthant (Fin n)) = ((n:ℝ)+1)*A at hv₃
  change (n:ℝ) ≤ A^2*(n+1)
  linarith only [mul_le_mul_of_nonneg_left hcs hn.le,congrArg (A*·) hv₃]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E}

/-- Changing the diagonal and constant pieces in the Gram decomposition
does not change either the radial normalization or the angular law. -/
theorem angularMean_eq (B : Basis (Fin n) ℝ E) (d a : ℝ) :
    angularMean (chamberDeformation B d a) d a 1 = chamberL B := by
  funext i
  simp only [chamberL,angularMean,angularW,gramQuadratic,← SignedSurvival.matrix_eq]

/-- Unit-sphere chamber centroid in the given basis. -/
def mean (B : Basis (Fin n) ℝ E) (i : Fin n) : ℝ := chamberL B i / √(n:ℝ)

theorem product (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ)) (i : Fin n) :
    ⟪B i, B.equivFun.symm (mean B)⟫ * mean B i ≤ (n + 1 : ℝ)/(n : ℝ)^2 := by
  have h := SignedSurvival.centroid_survival hs zero_lt_one (mean_eq hs hn) 0 0 i
  rw [chamber_gram] at h
  have hm : mean B = (√(n:ℝ))⁻¹ • chamberL B := by
    ext j; rw [mean,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [hm,map_smul,real_inner_smul_right,Pi.smul_apply,smul_eq_mul,
    mul_mul_mul_comm,← sq,inv_pow,Real.sq_sqrt hn.le,inv_mul_eq_div]
  have h₁ : ⟪B i, B.equivFun.symm (chamberL B)⟫ * chamberL B i ≤ ((n:ℝ)+1)/n := by
    rcases le_or_gt (⟪B i, B.equivFun.symm (chamberL B)⟫ * chamberL B i) 0 with he | he
    · exact he.trans (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (radialScale_sq hn) he.le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₂
    rw [le_div_iff₀ hn]
    linarith only [h₂,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)+1)]
  simpa only [div_div,← sq] using div_le_div_of_nonneg_right h₁ hn.le

theorem product_split (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ))
    (d a : ℝ) (i : Fin n) :
    let b := fun j => angularMean (chamberDeformation B d a) d a 1 j / √(n:ℝ)
    ⟪B i, B.equivFun.symm b⟫ * b i ≤ (n + 1 : ℝ)/(n : ℝ)^2 := by
  rw [angularMean_eq]
  exact product hs hn i

end SphericalCovering.ChartCentroid
end
