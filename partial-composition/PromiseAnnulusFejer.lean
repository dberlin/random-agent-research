module

public import PromiseAnnulusBand

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Real

def fejer (v : ℕ) (x : ℝ) := (‖dir v x‖/(v:ℝ))^2

def bump (v : ℕ) (x : ℝ) := Real.sin (v*x) * fejer v x

lemma sine_band (v : ℕ) : Band v (fun x => (Real.sin (v*x):ℂ)) := by
  have a : Band v (wave (-(v:ℤ))) := Band.basic _ (by simp)
  have b : Band v (wave (v:ℤ)) := Band.basic _ (by simp)
  have e : (fun x => (Real.sin (v*x):ℂ)) = fun x => (Complex.I/2)*
      (wave (-(v:ℤ)) x + (-1)*wave v x) := by
    funext x
    simp only [Complex.ofReal_sin,Complex.sin,wave,unitPhase,Int.cast_neg,Int.cast_natCast,
      neg_mul,Complex.ofReal_neg]
    ring
  rw [e]
  exact Band.scale _ (Band.add a (Band.scale _ b))

lemma fejer_formula (v : ℕ) (x : ℝ) : (fejer v x:ℂ) = ((v:ℂ)^2)⁻¹ *
    ∑ i ∈ Finset.range v, ∑ j ∈ Finset.range v, wave ((i:ℤ)+ -(j:ℤ)) x := by
  have e : (∑ i ∈ Finset.range v, ∑ j ∈ Finset.range v, wave ((i:ℤ)+ -(j:ℤ)) x) =
      dir v x * star (dir v x) := by
    simp only [dir,wave_add,wave_neg,star_sum,sum_mul,mul_sum]
    rw [sum_comm]
  rw [e,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,fejer,div_pow,
    Complex.ofReal_div,Complex.ofReal_pow (v:ℝ),Complex.ofReal_natCast,div_eq_inv_mul]

lemma fejer_band (v : ℕ) : Band v (fun x => (fejer v x:ℂ)) := by
  simp only [fejer_formula]
  apply Band.scale
  apply Band.sum (Finset.range v) (fun i x => ∑ j ∈ Finset.range v, wave ((i:ℤ)+ -(j:ℤ)) x)
  intro i hi
  apply Band.sum (Finset.range v) (fun j => wave ((i:ℤ)+ -(j:ℤ)))
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  exact Band.basic _ (abs_le.mpr ⟨by omega,by omega⟩)

lemma bump_band (v : ℕ) : Band (2*v) (fun x => (bump v x:ℂ)) := by
  rw [two_mul]
  simp only [bump,Complex.ofReal_mul]
  exact (sine_band v).mul (fejer_band v)

lemma fejer_unit {v : ℕ} (p : 0 < v) (x : ℝ) : fejer v x ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  exact (div_le_one (by positivity : (0:ℝ)<v)).mpr (dir_norm _ _)

lemma fejer_drop {v : ℕ} (p : 0 < v) (x : ℝ) : 1 - fejer v x ≤ (v*x)^2 := by
  have vp : (0:ℝ) < v := by positivity
  have h : (v:ℝ) * (1-(v*x)^2/2) ≤ ‖dir v x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [dir,Complex.re_sum]
    calc
      _ = ∑ _i ∈ Finset.range v, (1-(v*x)^2/2) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [wave,unitPhase,Int.cast_natCast,Complex.exp_ofReal_mul_I_re]
        have e : (i:ℝ) ≤ v := Nat.cast_le.mpr (mem_range.mp hi).le
        have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2) (sq_nonneg x)
        exact le_trans (by linarith only [l]) (Real.one_sub_sq_div_two_le_cos (x:=(i:ℝ)*x))
  have z : 1-(v*x)^2/2 ≤ ‖dir v x‖/(v:ℝ) := (le_div_iff₀ vp).mpr (by rw [mul_comm]; exact h)
  unfold fejer
  linarith only [z,sq_nonneg (1 - ‖dir v x‖/(v:ℝ))]

lemma bump_error {v : ℕ} (p : 0 < v) (x : ℝ) :
    |bump v x - v*x| ≤ 2*((v:ℝ)*|x|)^3 := by
  let t := (v:ℝ)*x
  have b : |t| = (v:ℝ)*|x| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← b]
  apply (abs_sub_le _ (Real.sin t) _).trans
  change |Real.sin t * fejer v x - Real.sin t| + |Real.sin t-t| ≤ _
  rw [← mul_sub_one,abs_mul,abs_sub_comm (fejer v x),abs_of_nonneg (sub_nonneg.mpr (fejer_unit p x)),
    abs_sub_comm (Real.sin t)]
  have a := mul_le_mul (Real.abs_sin_le_abs (x:=t)) (fejer_drop p x)
    (sub_nonneg.mpr (fejer_unit p x)) (abs_nonneg t)
  change _ ≤ |t| * t^2 at a
  rw [← sq_abs t] at a
  linarith only [a,Real.abs_sub_sin_le t,pow_nonneg (abs_nonneg t) 3]

end PartialComposition.PromiseGuard.Annulus
