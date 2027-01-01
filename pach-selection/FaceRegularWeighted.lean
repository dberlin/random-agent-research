module

public import FaceRegularMoment

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.HalfNormal
open Real Finset MeasureTheory Matrix Flux
variable {κ : Type} [Fintype κ] [DecidableEq κ] {h : ℝ}

def weighted (h : ℝ) (x : κ → ℝ) := radialWeight x*tilt h (∑ i, x i)
def mass (κ : Type) [Fintype κ] [DecidableEq κ] (h : ℝ) := ∫ x : κ → ℝ, weighted h x

def joint (h : ℝ) (x : κ → ℝ) (y : Fin 1 → ℝ) :=
  radialWeight x*radialWeight y*tilt h ((∑ i, x i)+y 0)

lemma weighted_int (hh : 0 < h) : Integrable (weighted (κ := κ) h) := by
  have hm : Measurable (radialWeight (κ := κ)) := (mask_meas true).mul (bell_cont 1).measurable
  have ht : Continuous (fun x : κ → ℝ => tilt h (∑ i, x i)) := by unfold tilt; fun_prop
  refine radial_int.mono' (hm.mul ht.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [weighted,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radial_nonneg x) (tilt_pos h _).le)]
  exact mul_le_of_le_one_right (radial_nonneg x) (tilt_le hh _)

lemma mass_nonneg (κ : Type) [Fintype κ] [DecidableEq κ] (h : ℝ) : 0 ≤ mass κ h :=
  integral_nonneg fun x => mul_nonneg (radial_nonneg x) (tilt_pos _ _).le

def unitMass := √(2*π)/2
lemma unitMass_pos : 0 < unitMass := by unfold unitMass; positivity

lemma radial_one : (∫ y : Fin 1 → ℝ, radialWeight y) = unitMass := by
  change test true (bell (1 : Matrix (Fin 1) (Fin 1) ℝ)) = √(2*π)/2
  simpa only [scalar,one_smul,inv_one,sqrt_one,one_pow,one_mul,Fintype.card_fin,pow_one]
    using scalar_test (κ := Fin 1) (t := 1) zero_lt_one

lemma joint_bound (hh : 0 < h) (x : κ → ℝ) (y : Fin 1 → ℝ) :
    let m := (Fintype.card κ:ℝ)
    step h m*((weighted h x-tilt h m*deltaEnergy x/(2*h))*radialWeight y-
      (weighted h x*(m+1)/(2*h))*deltaEnergy y) ≤ joint h x y := by
  have h₀ := extended_tilt hh (Nat.cast_nonneg _)
    (fun z => sum_energy x z) (y 0)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (radial_nonneg x) (radial_nonneg y)))
  simp only [deltaEnergy,weighted,Fintype.card_fin,Nat.cast_one,Fin.sum_univ_one]
  ring

lemma inner_bound (hh : 0 < h) (x : κ → ℝ) (hi : Integrable (joint h x)) :
    let m := (Fintype.card κ:ℝ)
    step h m*((weighted h x-tilt h m*deltaEnergy x/(2*h))*unitMass) ≤ ∫ y, joint h x y := by
  let m := (Fintype.card κ:ℝ)
  let a := weighted h x-tilt h m*deltaEnergy x/(2*h)
  let b := weighted h x*(m+1)/(2*h)
  have h₁ := (radial_int (κ := Fin 1)).const_mul a
  have h₂ := (delta_int (κ := Fin 1)).const_mul b
  have ht := integral_mono ((h₁.sub h₂).const_mul (step h m)) hi (joint_bound hh x)
  simp only [Pi.sub_apply] at ht
  rw [integral_const_mul,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,centered_moment,
    radial_one,mul_zero,sub_zero] at ht
  exact ht

lemma joint_integral (hh : 0 < h) (hi : Integrable (fun p : (κ → ℝ) × (Fin 1 → ℝ) => joint h p.1 p.2)) :
    step h (Fintype.card κ)*mass κ h*unitMass ≤ ∫ p : (κ → ℝ) × (Fin 1 → ℝ), joint h p.1 p.2 := by
  let m := (Fintype.card κ:ℝ)
  have h₁ := weighted_int (κ := κ) hh
  have h₂ := ((delta_int (κ := κ)).const_mul (tilt h m)).div_const (2*h)
  have h₃ := ((h₁.sub h₂).mul_const unitMass).const_mul (step h m)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have ht := integral_mono_ae h₃ hi.integral_prod_left
    (hi.prod_right_ae.mono fun x hx => inner_bound hh x hx)
  simp only [Pi.sub_apply] at ht
  rw [integral_const_mul,integral_mul_const,integral_sub h₁ h₂,integral_div,integral_const_mul,
    centered_moment,mul_zero,zero_div,sub_zero,← mul_assoc] at ht
  exact ht

end PachSelection.Orthant.HalfNormal
