module

public import FaceRegularJensen

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.HalfNormal
open Matrix MeasureTheory Real Flux Finset Filter
open scoped Matrix.Norms.Operator Topology
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def radialWeight (x : κ → ℝ) := mask true x*bell (1 : Matrix κ κ ℝ) x

def deltaEnergy (x : κ → ℝ) := radialWeight x*((∑ i, x i^2)-(Fintype.card κ:ℝ))

lemma radial_nonneg (x : κ → ℝ) : 0 ≤ radialWeight x :=
  mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (exp_pos _).le

lemma radial_int : Integrable (radialWeight (κ := κ)) := masked true (bell_integrable Matrix.PosDef.one)

lemma moment_int : Integrable (fun x : κ → ℝ => radialWeight x*(∑ i, x i^2)) := by
  have hi := masked true (score_integrable (Matrix.PosDef.one : (1 : Matrix κ κ ℝ).PosDef) 1)
  refine hi.congr (.of_forall fun x => ?_)
  simp only [quad,one_mulVec,dotProduct,radialWeight,sq]
  ring

lemma delta_int : Integrable (deltaEnergy (κ := κ)) := by
  change Integrable (fun x : κ → ℝ => radialWeight x*((∑ i, x i^2)-(Fintype.card κ:ℝ)))
  simp only [mul_sub]
  exact moment_int.sub (radial_int.mul_const _)

def scalar (κ : Type) [Fintype κ] [DecidableEq κ] (t : ℝ) := t • (1 : Matrix κ κ ℝ)

lemma scalar_inverse {t : ℝ} (ht : 0 < t) : (scalar κ t)⁻¹ = t⁻¹ • (1 : Matrix κ κ ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [scalar,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]

lemma scalar_test {t : ℝ} (ht : 0 < t) : test true (bell (scalar κ t)⁻¹) =
    (√t)^Fintype.card κ*(√(2*π)/2)^Fintype.card κ := by
  let b := 1/(2*t)
  let g := fun x : ℝ => (if 0 < x then (1:ℝ) else 0)*exp (-b*x^2)
  have he (x : κ → ℝ) : mask true x*bell (scalar κ t)⁻¹ x = ∏ i, g (x i) := by
    rw [bell,quad,scalar_inverse ht,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [g,prod_mul_distrib,← exp_sum,← mul_sum,mask,ite_true,positiveMask,dotProduct,sq]
    have hu : -(t⁻¹*(∑ i, x i*x i))/2 = -b*(∑ i, x i*x i) := by unfold b; ring
    rw [hu]
  have hg : (∫ x, g x) = √t*(√(2*π)/2) := by
    have hh : (∫ x, g x) = √(π/b)/2 := by
      rw [← integral_gaussian_Ioi b,← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (.of_forall fun x => by simp [g,Set.indicator])
    rw [hh,show π/b = t*(2*π) by unfold b; field_simp,Real.sqrt_mul ht.le,mul_div_assoc]
  simp only [test,he]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : κ => g)]
  simp only [hg,prod_const,card_univ,mul_pow]

theorem centered_moment : (∫ x : κ → ℝ, deltaEnergy x) = 0 := by
  let d := Fintype.card κ
  let c := (√(2*π)/2)^d
  have hh : HasDerivAt (fun t => test true (bell (scalar κ t)⁻¹))
      (((d:ℝ)/2)*c) 1 := by
    have h := ((((hasDerivAt_id' (1:ℝ)).sqrt one_ne_zero).pow d).mul_const c)
    have hh' := h.congr_deriv (show _ = ((d:ℝ)/2)*c by
      simp only [Real.sqrt_one,one_pow,mul_one]
      ring)
    refine hh'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact scalar_test ht
  have hd (s : ℝ) : HasDerivAt (scalar κ) (1 : Matrix κ κ ℝ) s := by
    unfold scalar
    refine ((hasDerivAt_id' s).smul_const (1 : Matrix κ κ ℝ)).congr_deriv ?_
    exact one_smul ℝ _
  have hp : (scalar κ 1).PosDef := by rw [scalar,one_smul]; exact Matrix.PosDef.one
  have hr := (integral_deriv true hd hp).unique hh
  have hs := scalar_test (κ := κ) (t := 1) zero_lt_one
  simp only [scalar,one_smul,inv_one,Real.sqrt_one,one_pow,one_mul] at hs
  simp only [scalar,one_smul,inv_one,rate,Matrix.one_mul] at hr
  have he : test true (fun x : κ → ℝ => quad 1 x*bell 1 x) =
      ∫ x : κ → ℝ, radialWeight x*(∑ i, x i^2) := by
    unfold test; apply integral_congr_ae
    exact .of_forall fun x => by simp only [radialWeight,quad,one_mulVec,dotProduct,sq]; ring
  rw [he] at hr
  simp only [deltaEnergy,mul_sub]
  rw [integral_sub moment_int (radial_int.mul_const _),integral_mul_const]
  change _ - (test true (bell (1 : Matrix κ κ ℝ)))*(d:ℝ) = 0
  rw [hs]
  unfold c d at *
  linarith only [hr]

end PachSelection.Orthant.HalfNormal
