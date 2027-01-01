module

public import PachRefineTube

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Metric MeasureTheory Real
open scoped Pointwise InnerProductSpace
variable {d : ℕ} {r s W : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def envelope (A : E) (r s W : ℝ) := s⁻¹ • tube A (r * (1 + (1+W)/d))

lemma envelope_compact (A : E) (r s W : ℝ) : IsCompact (envelope A r s W) :=
  (tube_compact _ _).smul _

lemma envelope_convex (A : E) (r s W : ℝ) : Convex ℝ (envelope A r s W) :=
  (tube_convex _ _).smul _

lemma envelope_zero (A : E) (hr : 0 < r) (hw : 0 ≤ W) : (0:E) ∈ envelope A r s W :=
  ⟨0,tube_zero _ (by positivity),smul_zero _⟩

lemma envelope_mem {A X y : E} (hr : 0 < r) (hs : 0 < s) (hw : 0 ≤ W)
    (hx : ‖X-A‖ ≤ r) (hproj : |⟪X-A,s • y⟫_ℝ| ≤ r^2/d)
    (hsize : ‖s • y‖^2 ≤ W * (r^2/d)) : s⁻¹ • X-y ∈ envelope A r s W := by
  refine ⟨X-s • y,tube_mem ?_,by dsimp only; rw [smul_sub,inv_smul_smul₀ hs.ne']⟩
  rw [sub_right_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real]
  have h := (abs_le.mp hproj).1
  have hn : 0 ≤ W * (r^2/d) := by positivity
  have e : (r * (1 + (1+W)/(d:ℝ)))^2 = r^2 + 2*(r^2/d) + 2*W*(r^2/d) + (r*((1+W)/d))^2 := by ring
  linarith only [h,hsize,hn,e,pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (r*((1+W)/(d:ℝ)))]

lemma ball_growth (hd : 0 < d) (hr : 0 < r) (hw : 0 ≤ W) (large : 2 ≤ r*d) :
    (r * (1+(1+W)/d)+2/((d:ℝ)^2))^d ≤ r^d*exp (2+W) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have small : 2/((d:ℝ)^2) ≤ r/d := by rw [sq,div_mul_eq_div_div]; gcongr; exact (div_le_iff₀ dp).mpr large
  have e : exp ((2+W)/(d:ℝ)) ^ d = exp (2+W) := by rw [← exp_nat_mul, mul_div_cancel₀ _ dp.ne']
  rw [← e,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hr.le)
  exact (add_le_add le_rfl small).trans_eq (by ring)

lemma envelope_volume {A : E} (hd : 0 < d) (ha : ‖A‖ ≤ 2) (hr : 0 < r) (hs : 0 < s)
    (hw : 0 ≤ W) (large : 2 ≤ r*d) :
    volume.real (envelope A r s W) ≤
      ((d:ℝ)^2+1)*(ballKappa d * (r^d*exp (2+W)))/s^d := by
  rw [envelope,scaled_volume _ hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound := tube_volume (R := r * (1 + (1+W)/d)) ha (by positivity) (pow_pos hd 2)
  rw [Nat.cast_pow] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ball_growth hd hr hw large) (ballKappa_pos hd).le) (by positivity))

end PachSelection.Refine
