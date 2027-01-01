module

public import PromiseSharpBand

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G N : ℕ}

def freqAt (t : Fin G → ℝ) (i : Fin G) := round (amp G*t i)

def profileOf (t : Fin G → ℝ) := ∏ i, (1 - multiplier (counts i) (freqAt t i))

def linearPhase (t θ : Fin G → ℝ) := unitPhase (∑ i, (freqAt t i:ℝ)*θ i)

lemma freq_le (t : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1) (i : Fin G) :
    |freqAt t i| ≤ (2:ℤ)^(100*G)+1 := by
  have h := Nat.zero_lt_of_lt i.isLt
  have a := abs_sub_round (amp G*t i)
  have e : |(freqAt t i:ℝ)| ≤ scale G+1 := by
    have r := abs_sub_le (freqAt t i:ℝ) (amp G*t i) 0
    rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_pos (amp_pos h),add_comm] at r
    exact r.trans (add_le_add ((mul_le_of_le_one_right (amp_pos h).le
      (unit i)).trans (amp_cap h)) (a.trans (by norm_num)))
  unfold scale at e
  exact_mod_cast e

lemma profile_unit (t : Fin G → ℝ) : 0 ≤ profileOf t ∧ profileOf t ≤ 1 := by
  have b (i : Fin G) := multiplier_range (show 0 < counts i by
    have := (scales (Nat.zero_lt_of_lt i.isLt)).lower i; omega) (freqAt t i)
  unfold profileOf
  exact ⟨prod_nonneg fun i _ => sub_nonneg.mpr (b i).2,
    prod_le_one₀ (fun i _ => sub_nonneg.mpr (b i).2) (fun i _ => sub_le_self _ (b i).1)⟩

lemma profile_high (t : Fin G → ℝ) (high : ∀ i : Fin G, 1/(2:ℝ)^i.val ≤ t i) :
    profileOf t = 1 := by
  unfold profileOf
  apply prod_eq_one
  intro i _
  have h := Nat.zero_lt_of_lt i.isLt
  have a : 64*cut i = amp G * (1/(2:ℝ)^i.val) := by
    unfold cut amp scale; field_simp
  have le := mul_le_mul_of_nonneg_left (high i) (amp_pos h).le
  rw [← a] at le
  have floor : (counts i:ℝ) ≤ cut i := Nat.floor_le ((by norm_num : (0:ℝ) ≤ 4).trans (cut_large i))
  have near := (abs_le.mp (abs_sub_round (amp G*t i))).2
  have out : 4*(counts i:ℝ) ≤ (freqAt t i:ℝ) := by
    unfold freqAt; linarith only [cut_large i,floor,le,near]
  have far : 4*(counts i:ℤ) ≤ |freqAt t i| := (show 4*(counts i:ℤ) ≤ freqAt t i by
    exact_mod_cast out).trans (le_abs_self _)
  rw [PromiseGuard.Annulus.cutoff far,sub_zero]

lemma phase_prod (t θ : Fin G → ℝ) : linearPhase t θ = ∏ i, wave (freqAt t i) (θ i) := by
  simp only [linearPhase,wave,unitPhase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

lemma wave_eval (t : Fin G → ℝ) (safe : ∀ i, |freqAt t i|+4*(counts i:ℤ) ≤ N)
    (p : 0 < N) :
    (∑ s : Mesh G N, sigma s * linearPhase t (theta s)) = (profileOf t:ℂ) := by
  simp only [sigma,phase_prod,theta,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ => Option (Fin N))
    (fun i z => weights N (counts i) z * wave (freqAt t i) (pointAngle N z)),profileOf,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [mesh_eval,window_sample p (safe i),Complex.ofReal_sub,Complex.ofReal_one]
  simp [wave]

end PartialComposition.Sharp
