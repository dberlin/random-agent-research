module

public import TotalOrScale

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Real
variable {a b : ℝ} {m k : ℕ}

private lemma inner (wolf : DeWolf a b) (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let D := udeg (ordinary (Fin k)) (problem k) (1/(6*m))
    min 1 (a/2) * scale k m ≤ (D:ℝ) ∧ (D:ℝ) ≤ max 6 (4*b) * scale k m := by
  intro D
  have u : (1:ℝ) ≤ m := by exact_mod_cast hm
  have upper : (D:ℝ) ≤ k := by
    have e := udeg_le (close_label (ordinary (Fin k)) (problem k) (show 0 ≤ 1/(6*(m:ℝ)) by positivity))
    rw [Fintype.card_fin] at e
    exact Nat.cast_le.mpr e
  have nn : 0 ≤ scale k m := le_min (by positivity) (sqrt_nonneg _)
  by_cases one : k = 1
  · have hh : 1 ≤ D := udeg_pos (nonconstant hk) (by positivity)
      ((div_lt_iff₀ (by positivity : 0 < 6*(m:ℝ))).mpr (by linarith))
    have he : (1:ℝ) ≤ D := by exact_mod_cast hh
    have s : scale k m = 1 := by
      rw [one,scale,Nat.cast_one,one_mul,min_eq_left]
      exact le_sqrt_of_sq_le (by linarith [log_nonneg u])
    rw [s,mul_one,mul_one]
    rw [one,Nat.cast_one] at upper
    exact ⟨(min_le_left _ _).trans he,upper.trans (le_max_of_le_left (by norm_num))⟩
  have big : 2 ≤ k := by omega
  let t := min ((2:ℝ)^k) (12*m)
  have tp : 3 ≤ t := le_min ((by norm_num : (3:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) big)) (by linarith)
  have ht : 0 < t := by linarith
  have mp : (0:ℝ) < m := by linarith
  obtain ⟨lo,hi⟩ := wolf k big (1/t) (one_div_le_one_div_of_le ht (min_le_left _ _))
    (one_div_le_one_div_of_le (by norm_num) tp)
  rw [one_div_one_div,recode] at lo hi
  have hη : 1/(6*(m:ℝ)) = 2*(1/(12*m)) := by field_simp; norm_num
  have le : udeg (ordinary (Fin k)) (problem k) (2*(1/t)) ≤ D := by
    apply monotone _ (by positivity)
    rw [hη]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht (min_le_right _ _)) (by norm_num)
  obtain ⟨low,high,sat⟩ := compare hm hk
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) nn).trans ?_
    have up : (udeg (ordinary (Fin k)) (problem k) (2*(1/t)):ℝ) ≤ D := by exact_mod_cast le
    linarith only [lo,up,mul_le_mul_of_nonneg_left low ha.le]
  rcases le_total ((2:ℝ)^k) (12*m) with h|h
  · exact upper.trans ((sat h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nn))
  · have eq : 2*(1/t) = 1/(6*(m:ℝ)) := by rw [show t = _ from min_eq_right h,← hη]
    rw [eq] at hi
    exact hi.trans ((by linarith only [mul_le_mul_of_nonneg_left high hb.le] :
      b * √((k:ℝ)*log t) ≤ 4*b*scale k m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) nn))

/-- Application of Theorem 16. Only `wolf` is external, and its range
    excludes both k=1 and all below-threshold accuracies. -/
theorem central_or (wolf : DeWolf a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      let D := udeg (blocks fun _ : Fin (2*m-1) => Fin k)
        (composition (slice (2*m-1)) fun _ => problem k) (1/3)
      c * scale k m ≤ (D:ℝ) ∧ (D:ℝ) ≤ C * scale k m := by
  refine ⟨min 1 (a/2)/3,max 6 (4*b),by positivity,by positivity,fun m k hm hk => ?_⟩
  obtain ⟨lo,hi⟩ := inner wolf ha hb hm hk
  obtain ⟨_,up,down⟩ := slice_composition hm (problem k)
  have low := lo.trans (Nat.cast_le.mpr down)
  rw [Nat.cast_mul,Nat.cast_ofNat] at low
  exact ⟨by linarith only [low],(Nat.cast_le.mpr up).trans hi⟩

end PartialComposition.Unbounded.TotalOr
