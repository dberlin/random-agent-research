module

public import ExteriorConeMass

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Finset Real

variable {s : Strip} {n : ℕ} {K : ℝ}

private def coeff (s : Strip) (i j : ℕ) := Binary.scaled (literal s i j 0)

/-- Keep the quadratic in the radius coordinate; bound all other modes absolutely. -/
private def low (s : Strip) (i j : ℕ) : ℤ :=
  if i < 3 ∧ j = 0 then coeff s i j else -|coeff s i j|

private def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => isum f k + f k

private lemma isum_eq (f : ℕ → ℤ) (k : ℕ) : isum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [isum]
  | succ k ih => rw [isum,ih,sum_range_succ]

private def goalInt : Strip → ℤ
  | .first => 640
  | .second => 195
  | .third => 55

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem certificate (s : Strip) :
    goalInt s * (Binary.scale : ℤ) ≤ 1000 * isum (fun i => isum (low s i) (nt s)) (nr s) ∧
    0 ≤ coeff s 2 0 ∧ coeff s 1 0 + 4*coeff s 2 0 ≤ 0 := by
  cases s <;> decide +kernel

private lemma low_sum (s : Strip) :
    tailL s * (Binary.scale : ℝ) ≤ ∑ i ∈ range (nr s), ∑ j ∈ range (nt s), (low s i j : ℝ) := by
  have h := (certificate s).1
  simp only [isum_eq] at h
  rw [show tailL s = (goalInt s : ℝ)/1000 by cases s <;> norm_num [tailL,goalInt],
    div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm _ (1000:ℝ)]
  exact_mod_cast h

private lemma quadratic (s : Strip) {u : ℝ} (hu : |u| ≤ 1) :
    (coeff s 1 0 : ℝ)*(u-1) + (coeff s 2 0 : ℝ)*(cheb u 2-1) ≥ 0 := by
  have h₁ : (coeff s 1 0 : ℝ) + 4*coeff s 2 0 ≤ 0 := by exact_mod_cast (certificate s).2.2
  have h₂ : (0:ℝ) ≤ coeff s 2 0 := by exact_mod_cast (certificate s).2.1
  have h₃ := sub_nonpos.mpr ((le_abs_self u).trans hu)
  simp only [cheb]
  linarith only [mul_nonneg_of_nonpos_of_nonpos h₁ h₃,
    mul_nonneg h₂ (sq_nonneg (u-1))]

private lemma mode (s : Strip) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (i j : ℕ) :
    (low s i j : ℝ) +
      (if i = 1 ∧ j = 0 then (coeff s 1 0 : ℝ)*(u-1) else 0) +
      (if i = 2 ∧ j = 0 then (coeff s 2 0 : ℝ)*(cheb u 2-1) else 0) ≤
      (coeff s i j : ℝ)*cheb u i*cheb v j := by
  unfold low
  split
  · rename_i h
    obtain ⟨hi,rfl⟩ := h
    interval_cases i <;> norm_num [cheb] <;> linarith
  · rename_i h
    rw [ite_eq_right (by omega : ¬ (i = 1 ∧ j = 0)),ite_eq_right (by omega : ¬ (i = 2 ∧ j = 0)),
      add_zero,add_zero,Int.cast_neg,Int.cast_abs]
    apply (abs_le.mp (show |(coeff s i j : ℝ)*cheb u i*cheb v j| ≤ |(coeff s i j : ℝ)| from ?_)).1
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (cheb_bound hv j)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hu i))

theorem scale_lower (hs : s.Covers n K) : tailL s ≤ C16.L s n K := by
  obtain ⟨hx,hy⟩ := coords hs
  have h₁ : 1 < nr s := by cases s <;> decide
  have h₂ : 2 < nr s := by cases s <;> decide
  have h₀ : 0 < nt s := by cases s <;> decide
  have he := sum_le_sum (s := range (nr s)) fun i _ =>
    sum_le_sum (s := range (nt s)) fun j _ => mode s hx hy i j
  simp only [sum_add_distrib,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_range,
    h₀,h₁,h₂,↓reduceIte] at he
  have hp : 0 < (Binary.scale : ℝ) := by unfold Binary.scale; positivity
  rw [← mul_le_mul_iff_left₀ hp,C16.L,field,sum_mul]
  refine (low_sum s).trans (le_trans ?_ (le_trans he ?_))
  · linarith only [quadratic s hx]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [weight_dyadic (mem_range.mp hi) (mem_range.mp hj) (by cases s <;> decide : 0 < width s)]
  push_cast
  unfold coeff
  field_simp

end SphericalCovering.AngularLoss.Exterior.C16.Cone
