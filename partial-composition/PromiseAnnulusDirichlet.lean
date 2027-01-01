module

public import PromiseAnnulusGrid

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Real
variable {N M : ℕ}

def dir (M : ℕ) (x : ℝ) := ∑ i ∈ Finset.range M, wave i x

lemma dir_norm (M : ℕ) (x : ℝ) : ‖dir M x‖ ≤ M := by
  unfold dir
  apply (norm_sum_le ..).trans
  simp

lemma chord (x : ℝ) : ‖unitPhase x - 1‖ = 2*|Real.sin (x/2)| := by
  unfold unitPhase
  rw [mul_comm (x:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma dir_bound (M : ℕ) {x : ℝ} (small : |x| ≤ π) : ‖dir M x‖ * |x| ≤ π := by
  have h : dir M x * (unitPhase x - 1) = unitPhase x ^ M - 1 := by
    have e (i : ℕ) : wave i x = unitPhase x ^ i := by rw [wave,Int.cast_natCast,phase_pow]
    simp only [dir,e,geom_sum_mul]
  have z : ‖dir M x‖ * ‖unitPhase x - 1‖ ≤ 2 := by
    rw [← norm_mul,h]
    apply (norm_sub_le ..).trans
    rw [norm_pow,norm_phase,one_pow,norm_one]; norm_num
  have t := Real.mul_abs_le_abs_sin (x:=x/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,div_le_iff₀ pi_pos] at t
  rw [chord] at z
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (dir M x)),
    mul_le_mul_of_nonneg_right z pi_pos.le]

lemma dir_frequency (pos : 0 < N) (k : ℤ)
    (noAlias : ∀ i ∈ Finset.range M, |(i:ℤ)+k| < (N:ℤ)) :
    ∑ j ∈ Finset.range N, dir M (angle N j)*wave k (angle N j) =
      if 0 ≤ -k ∧ -k < (M:ℤ) then (N:ℂ) else 0 := by
  simp only [dir,sum_mul,← wave_add]
  rw [sum_comm]
  have e (i : ℕ) (hi : i ∈ Finset.range M) := orthogonal pos ((i:ℤ)+k) (noAlias i hi)
  rw [sum_congr rfl e]
  split
  · rename_i h
    rw [sum_eq_single_of_mem (-k).toNat (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    intro i _ ne
    exact ite_eq_right (by omega)
  rename_i h
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  exact ite_eq_right (by omega)

lemma dir_energy (pos : 0 < N) (small : M ≤ N) :
    ∑ j ∈ Finset.range N, ‖dir M (angle N j)‖^2 = (M:ℝ)*N := by
  have e (x) : ((‖dir M x‖^2:ℝ):ℂ) =
      ∑ i ∈ Finset.range M, dir M x * wave (-(i:ℤ)) x := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← mul_sum]
    congr 1
    simp only [dir,wave_neg,Complex.star_def,map_sum]
  have a (i : ℕ) (hi : i ∈ Finset.range M) :
      ∑ j ∈ Finset.range N, dir M (angle N j)*wave (-(i:ℤ)) (angle N j) = N := by
    have := mem_range.mp hi
    rw [dir_frequency pos _ (by
      intro l hl
      have := mem_range.mp hl
      exact abs_lt.mpr ⟨by omega,by omega⟩),ite_eq_left (by omega)]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,e]
  rw [sum_comm,sum_congr rfl a]
  simp

end PartialComposition.PromiseGuard.Annulus
