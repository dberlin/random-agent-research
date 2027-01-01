module

public import PromiseSharpWave

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G : ℕ}

def tolerance (G : ℕ) (a : ℝ) := (G:ℝ)*(scale G*((G:ℝ)+1)*a^2+a)

lemma route_error {a : ℝ} (ha : 0 ≤ a) (small : a ≤ 1) (θ : Fin G → ℝ)
    (inside : ∀ i, |θ i| ≤ a) (i) :
    |route θ i - amp G * θ i| ≤ scale G*((G:ℝ)+1)*a^2 := by
  have h := Nat.zero_lt_of_lt i.isLt
  let C := ∏ j ∈ before i, Real.cos (θ j)
  have d : |C-1| ≤ (G:ℝ)*a^2 := by
    have card : (before i).card ≤ G := (card_le_univ _).trans_eq (Fintype.card_fin G)
    exact (cos_product θ inside (before i)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr card) (sq_nonneg _))
  have b : |Real.sin (θ i)-θ i| ≤ a^2 := by
    rw [abs_sub_comm]
    have e := Real.abs_sub_sin_le (θ i)
    have l := pow_le_pow_left₀ (abs_nonneg _) (inside i) 3
    have f : a^3 ≤ a^2 := pow_le_pow_of_le_one ha small (by decide)
    linarith only [e,l,f,sq_nonneg a]
  have z : |Real.sin (θ i)*C-θ i| ≤ ((G:ℝ)+1)*a^2 := by
    apply (abs_sub_le _ (Real.sin (θ i)) _).trans
    rw [← mul_sub_one,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans d) b
  rw [route,← mul_sub,abs_mul,abs_of_pos (amp_pos h),mul_assoc]
  exact mul_le_mul (amp_cap h) z (abs_nonneg _) (scale_pos _).le

lemma linearize (t θ : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (small : a ≤ 1) (inside : ∀ i, |θ i| ≤ a) :
    ‖phase (route θ) t-linearPhase t θ‖ ≤ tolerance G a := by
  apply (phase_distance _ _).trans
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have step (i) : |route θ i * t i - (freqAt t i:ℝ)*θ i| ≤ scale G*((G:ℝ)+1)*a^2 + a := by
    apply (abs_sub_le _ (amp G*θ i*t i) _).trans
    rw [← sub_mul,abs_mul,mul_right_comm (amp G) (θ i) (t i),← sub_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unit i)).trans
      (route_error ha small θ inside i))
      ((mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans (inside i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,tolerance] using
    sum_le_sum (s:=univ) (fun i _ => step i)

end PartialComposition.Sharp
