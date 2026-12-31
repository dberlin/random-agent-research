module

public import TotalOrDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Real

/-- The requested degree scale, with natural logarithms. -/
def scale (k m : ℕ) := min (k:ℝ) (√((k:ℝ)*(1+log m)))

private lemma two : 1/2 ≤ log 2 := by
  have t := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at t
  linarith

private lemma log_bounds {m : ℕ} (hm : 1 ≤ m) :
    (1+log m)/2 ≤ log (12*m) ∧ log (12*m) ≤ 11*(1+log m) := by
  have u : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a := two.trans (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 12))
  rw [log_mul (by norm_num) (by positivity)]
  constructor <;> linarith [log_nonneg u,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

lemma compare {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let t := min ((2:ℝ)^k) (12*m)
    scale k m ≤ 2 * √((k:ℝ)*log t) ∧ √((k:ℝ)*log t) ≤ 4 * scale k m ∧
      ((2:ℝ)^k ≤ 12*m → (k:ℝ) ≤ 6 * scale k m) := by
  intro t
  have u : (1:ℝ) ≤ m := by exact_mod_cast hm
  have v : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kn : (0:ℝ) ≤ k := by positivity
  have l := log_nonneg u
  have B := log_bounds hm
  have s := sq_sqrt (show 0 ≤ (k:ℝ)*(1+log m) by positivity)
  have c := mul_le_mul_of_nonneg_left two kn
  have d := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))) kn
  have t1 : 1 ≤ t := le_min (one_le_pow₀ (by norm_num)) (by linarith)
  have sqt := sq_sqrt (show 0 ≤ (k:ℝ)*log t from mul_nonneg kn (log_nonneg t1))
  refine ⟨?_,?_,?_⟩
  · rcases le_total ((2:ℝ)^k) (12*m) with e|e
    · have a : (k:ℝ)*(1/2) ≤ log t := by rw [show t = _ from min_eq_left e,log_pow]; exact c
      refine (min_le_left (k:ℝ) _).trans (le_of_sq_le_sq ?_ (by positivity))
      nlinarith only [sqt,mul_le_mul_of_nonneg_left a kn,sq_nonneg (k:ℝ)]
    · have a : (1+log m)/2 ≤ log t := by rw [show t = _ from min_eq_right e]; exact B.1
      refine (min_le_right _ (√((k:ℝ)*(1+log m)))).trans (le_of_sq_le_sq ?_ (by positivity))
      nlinarith only [s,sqt,mul_le_mul_of_nonneg_left a kn,sq_nonneg (√((k:ℝ)*log t))]
  · have a := log_le_log (show 0 < t by linarith) (min_le_left ((2:ℝ)^k) (12*m))
    rw [log_pow] at a
    have b := log_le_log (show 0 < t by linarith) (min_le_right ((2:ℝ)^k) (12*m))
    unfold scale
    rcases min_choice (k:ℝ) (√((k:ℝ)*(1+log m))) with e|e <;> rw [e] <;>
      refine le_of_sq_le_sq ?_ (by positivity)
    · nlinarith only [sqt,mul_le_mul_of_nonneg_left (a.trans d) kn,sq_nonneg (k:ℝ)]
    · nlinarith only [sqt,s,mul_le_mul_of_nonneg_left (b.trans B.2) kn,
        sq_nonneg (√((k:ℝ)*(1+log m)))]
  · intro e
    have a := log_le_log (by positivity) e
    rw [log_pow] at a
    have le : (k:ℝ) ≤ 22*(1+log m) := by linarith [B.2]
    unfold scale
    rcases min_choice (k:ℝ) (√((k:ℝ)*(1+log m))) with h|h <;> rw [h]
    · linarith
    · apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left le kn,s,sq_nonneg (√((k:ℝ)*(1+log m)))]

end PartialComposition.Unbounded.TotalOr
