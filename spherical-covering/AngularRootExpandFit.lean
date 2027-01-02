module

public import AngularRootFit
public import AngularRootMiddleTail
public import AngularRootGuideTailDivided

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Finset Real Set Exterior Exterior.Diagonal Exterior.C14 AngularBands.Polynomial

variable {r x T : ℝ} {a b i : ℕ}

private theorem mixed_fit (hr : r ∈ Icc (-3.5:ℝ) 3.5) (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    (hne : x ≠ r) (ht : T ∈ Icc (0:ℝ) 1) (hi : i ≤ 30) (hab : a+b ≤ 1) :
    Fit r x (fun y => mixed 46 6.5 T y i a b) (fun y => mixedPoly 46 6.5 T y i a b) (1/10^90) := by
  let w (j : ℕ) := (i.choose j:ℝ)*T^(i-j)*(√6.5/((46:ℕ):ℝ))^j
  have h (j : ℕ) (hj : j ∈ range (i+1)) :
      Fit r x (fun y => w j*moment 46 y (i+a+b) (j+b))
        (fun y => w j*series 46 (i+a+b) (j+b) 1122 y) ((i.choose j:ℝ)*(1/10^100)) := by
    have hj' := mem_range.mp hj
    have he : Fit r x (fun y => moment 46 y (i+a+b) (j+b)) (series 46 (i+a+b) (j+b) 1122)
        (1/10^100) := middle_divided (by omega) (by omega) hr hx hne
    apply (he.scale hne (w j)).mono
    have ht₀ := ht.1
    have hw : √6.5/((46:ℕ):ℝ) ≤ 1 := (div_le_one (by norm_num)).mpr (sqrt_le_iff.mpr (by norm_num))
    rw [abs_of_nonneg (by unfold w; positivity)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hw)).trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ ht.1 ht.2))) (by norm_num)
  have hq : (fun y => mixedPoly 46 6.5 T y i a b) =
      fun y => ∑ j ∈ range (i+1), w j*series 46 (i+a+b) (j+b) 1122 y := by
    funext y
    unfold mixedPoly w
    exact sum_congr rfl fun j _ => by ring
  rw [hq]
  apply (Fit.sum h hne).mono
  rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
  have hpow : ((2^i:ℕ):ℝ) ≤ ((2^30:ℕ):ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi
  norm_num at hpow ⊢
  linarith only [hpow]

theorem expansion_fit (hr : r ∈ Icc (-3.5:ℝ) 3.5) (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    (hne : x ≠ r) (ht : T ∈ Icc (0:ℝ) 1) (h : ℕ → ℝ)
    (hh : ∑ i ∈ range 31, |h i| ≤ 10^40) (hab : a+b ≤ 1) :
    Fit r x (fun y => expansion 46 6.5 T y 30 h a b)
      (fun y => expandPoly 46 6.5 T y 30 h a b) (1/10^50) := by
  have hi (i) (hi : i ∈ range 31) :=
    (mixed_fit (i := i) hr hx hne ht (Nat.le_of_lt_succ (mem_range.mp hi)) hab).scale hne (h i)
  apply (Fit.sum hi hne).mono
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1/10^90)).trans (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell
