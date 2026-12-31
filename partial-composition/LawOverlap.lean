module

public import ProductLawForward

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {b : I → ℝ}

private lemma quadratic (v u : Cube I → ℝ) (hv : unifAvg (fun x => v x ^ 2) = 1)
    (hu : unifAvg (fun x => u x ^ 2) = 1) (c : ℝ) :
    unifAvg (fun x => (v x + c*u x)^2) = 1 + c^2 + 2*c*unifAvg (fun x => v x*u x) := by
  have h (x) : (v x + c*u x)^2 = v x^2 + c^2*u x^2 + 2*c*(v x*u x) := by ring
  simp_rw [h]
  rw [unifAvg_add,unifAvg_add,unifAvg_mul_left,unifAvg_mul_left,hv,hu,mul_one]

/-- The two normalized square roots may have either sign. -/
lemma separation (v u : Cube I → ℝ) (hv : unifAvg (fun x => v x ^ 2) = 1)
    (hu : unifAvg (fun x => u x ^ 2) = 1) :
    unifAvg (fun x => |v x ^ 2 - u x ^ 2|) ^ 2 ≤ 4*(1 - unifAvg (fun x => v x*u x)^2) := by
  let a x := |v x + (-1)*u x|
  let c x := |v x + 1*u x|
  have h : unifAvg (fun x => a x*c x) ^ 2 ≤
      unifAvg (fun x => a x^2) * unifAvg (fun x => c x^2) := by
    simp only [unifAvg,smul_eq_mul,mul_pow]
    rw [mul_mul_mul_comm _ (∑ x, a x^2),← sq]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ a c) (sq_nonneg _)
  have he (x) : |v x ^ 2 - u x ^ 2| = a x*c x := by
    unfold a c
    rw [← abs_mul]
    congr 1
    ring
  simp_rw [he]
  apply h.trans
  simp only [a,c,sq_abs]
  rw [quadratic _ _ hv hu,quadratic _ _ hv hu]
  exact le_of_eq (by ring)

lemma overlap (w : I → ℝ) (b : I → ℝ) (z : ℝ) :
    unifAvg (fun x => criticalProjection w b z x * sqrtDensity b x) =
      unifAvg (projectedDensity w b z) := by
  unfold projectedDensity
  simp only [sq,walsh_parseval,criticalProjection,walshCoeff_spectralApplyReal]
  refine sum_congr rfl fun J _ => ?_
  unfold cut
  split <;> ring

theorem distance (w : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (z : ℝ)
    (pos : 0 < unifAvg (projectedDensity w b z)) :
    let g := projectedDensity w b z
    unifAvg (fun x => |(unifAvg g)⁻¹*g x - prodDensity b x|)^2 ≤ 4 * lostMass w b z := by
  intro g
  let a := (Real.sqrt (unifAvg g))⁻¹
  let v x := a * criticalProjection w b z x
  have ha : a^2 = (unifAvg g)⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt pos.le]
  have sqv (x) : v x ^ 2 = (unifAvg g)⁻¹ * g x := by
    change (a * criticalProjection w b z x)^2 = (unifAvg g)⁻¹ * criticalProjection w b z x ^ 2
    rw [mul_pow,ha]
  have hv : unifAvg (fun x => v x ^ 2) = 1 := by
    simp_rw [sqv]
    rw [unifAvg_mul_left,inv_mul_cancel₀ pos.ne']
  have hu : unifAvg (fun x => sqrtDensity b x ^ 2) = 1 := by
    simp_rw [sqrtDensity_sq hb]
    exact unifAvg_prodDensity b
  have dot : unifAvg (fun x => v x * sqrtDensity b x) ^ 2 = unifAvg g := by
    simp only [v,mul_assoc]
    rw [unifAvg_mul_left,overlap,mul_pow,ha]
    change (unifAvg g)⁻¹ * unifAvg g ^ 2 = _
    rw [sq,← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  have price := separation _ _ hv hu
  rw [dot,show unifAvg g = 1-lostMass w b z from projectedDensity_mass w b hb z,sub_sub_cancel] at price
  simpa only [sqv,sqrtDensity_sq hb] using price

end PartialComposition.ProductLaw.Finite
