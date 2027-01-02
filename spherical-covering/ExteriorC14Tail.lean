module

public import ExteriorC14Arithmetic

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C14
open Diagonal SignedTangent Real Set MeasureTheory

/-! Uniform Taylor errors on all three strips. The integer products bound
the first omitted term even after both differentiations (m ≤ 25+4).
They do not require a Gamma approximation or an interval-arithmetic oracle. -/

variable {n d j m : ℕ} {x : ℝ}

private lemma q00 (hn : 41 ≤ (n:ℝ)) : moment n 0 0 0 ≤ 2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hx : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hj := J_pos hp hm hx
  have h := tilted_second hp hm hx
  simp [B,A] at h
  rw [base,Axis.mass_eq (by linarith) hx,div_le_iff₀ (div_pos hd hp),SignedTangent.R,
    div_le_iff₀ hj]
  have hb : q n (n-1) 0 ≤ 1.5 * J n (n-1) 0 := by
    by_contra! hh
    have hs := pow_lt_pow_left₀ hh (by positivity) (by norm_num : (2:ℕ) ≠ 0)
    field_simp at h
    linarith only [hs,h,sq_nonneg (J n (n-1) 0),mul_lt_mul_of_pos_left hs hp,
      mul_nonneg hp.le (sq_nonneg (J n (n-1) 0))]
  exact hb.trans (mul_le_mul_of_nonneg_right (by field_simp;linarith) hj.le)

private lemma qbase (hn : 41 ≤ (n:ℝ)) (d : ℕ) : moment n 0 d 0 ≤ 2 := by
  by_cases hh : d = 0
  · subst d
    exact q00 hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hi : IntegrableOn (angularKernel n 0) (Ioi 0) := by
    by_contra h
    exact (ConeTransfer.mass_pos_ray (by linarith) hx).ne' (integral_undef h)
  have hj := Diagonal.integrable (by linarith) hx (f := fun z => z.1^d) (by fun_prop)
  apply le_trans _ (q00 hn)
  simp only [moment,pow_zero,one_mul]
  apply integral_mono_ae hj hi
  filter_upwards with y
  have h₁ : angularZ n 0 y ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (by simp;positivity)))
  have h₀ : 0 ≤ angularZ n 0 y := inv_nonneg.mpr (sqrt_nonneg _)
  exact mul_le_of_le_one_left (by unfold angularKernel;simp;positivity) (pow_le_one₀ h₀ h₁)

private lemma qbound (hn : 41 ≤ (n:ℝ)) (d j : ℕ) :
    moment n 0 (d+j) j ≤ ((2^(j/2+1)*(j/2).factorial:ℕ):ℝ) := by
  have hn' : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  induction j using Nat.twoStepInduction with
  | zero => simpa using qbase hn d
  | one =>
    rw [q_one hn' d]
    have hd : 0 < 1+((d:ℝ)-1)/n := by field_simp;linarith
    norm_num
    rw [← one_div,div_le_iff₀ hd]
    field_simp
    linarith
  | more j ih _ =>
    rw [← Nat.add_assoc,q_pair hn' (by omega : j ≤ d+j),
      show (j+2)/2 = j/2+1 by omega,Nat.factorial_succ,pow_succ]
    have hq : 0 ≤ moment n 0 (d+j) j := moment_nonneg hn'
      ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩ _ _
    refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
    have he : (j:ℝ)+1 ≤ 2*((j/2:ℕ)+1:ℝ) := by exact_mod_cast (show j+1 ≤ 2*(j/2+1) by omega)
    refine (mul_le_mul he ih hq (by positivity)).trans_eq ?_
    push_cast
    ring

private def top : ℕ → ℕ
  | 0 => 2856658246041600
  | k+1 => top k * ((2*k+69)*(2*k+30)*441)

private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * ((2*k+1)*(2*k+2)*4100)

private lemma bot_pos (k : ℕ) : 0 < bot k := by
  induction k with
  | zero => decide
  | succ k ih => rw [bot];positivity

set_option maxRecDepth 2000 in
private lemma tail_check : top 90 * 10^24 ≤ 5*bot 90 := by decide +kernel

private lemma step_bound (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 29) (hj : j ≤ 29)
    (k : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) :
    |(ratio (invDim n) d j (2*k):ℝ)| * x^2 ≤
      (((2*k+69)*(2*k+30)*441:ℕ):ℝ)/(((2*k+1)*(2*k+2)*4100:ℕ):ℝ) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ 29 := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ 29 := by exact_mod_cast hj
  unfold ratio invDim
  push_cast
  have hr : 0 ≤ 1+((d:ℝ)+2*k-1)*(1/(n:ℝ)) := by field_simp;linarith
  have hb : 1+((d:ℝ)+2*k-1)*(1/(n:ℝ)) ≤ (2*k+69)/41 := by
    field_simp
    linarith only [hd',hn,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) k)]
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul hb (show (j:ℝ)+2*k+1 ≤ 2*k+30 by linarith) (by positivity) (by positivity))
    (by positivity)) (pow_le_pow_left₀ hx₀ hx₁ 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

private lemma radius_bound (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 29) (hj : j ≤ 29)
    (k : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) :
    radius n (d+j) j (2*k) x ≤ (top k:ℝ)/bot k := by
  have hn' : 3 < (n:ℝ) := by linarith
  induction k with
  | zero =>
    have hp : 0 < (n:ℝ) := by linarith
    have hx : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
    simp only [Nat.mul_zero,radius,coef,pow_zero,mul_one,abs_of_nonneg (moment_nonneg hn' hx _ _)]
    refine (qbound hn d j).trans ?_
    rw [bot,top,Nat.cast_one,div_one]
    apply Nat.cast_le.mpr
    have hl : j/2 ≤ 14 := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hl 1))
      (Nat.factorial_le hl)).trans (by decide)
  | succ k ih =>
    have hb : 0 < (bot k:ℝ) := by exact_mod_cast bot_pos k
    rw [Nat.mul_succ,radius,coef_step hn',abs_mul,pow_add]
    have hs := step_bound hn hd hj k hx₀ hx₁
    calc
      _ = radius n (d+j) j (2*k) x * (|(ratio (invDim n) d j (2*k):ℝ)| * x^2) := by
        unfold radius
        ring
      _ ≤ _ := (mul_le_mul ih hs (by positivity) (by positivity)).trans_eq (by
        rw [top,bot,Nat.cast_mul (top k),Nat.cast_mul (bot k),div_mul_div_comm])

/-- Uniform across the closed calibration rectangle, including both
endpoint derivatives via the shifted moment formulas. -/
theorem tail180 (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 29) (hj : j ≤ m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) : radius n m j 180 x ≤ 5/10^24 := by
  have h := radius_bound hn (by omega : m-j ≤ 29) (hj.trans hm) 90 hx₀ hx₁
  rw [Nat.sub_add_cancel hj] at h
  refine h.trans ?_
  have hb : 0 < (bot 90:ℝ) := by exact_mod_cast bot_pos 90
  rw [div_le_div_iff₀ hb (by norm_num : (0:ℝ) < 10^24)]
  exact_mod_cast tail_check

/-- Orders 180, 181 and 182 are exclusive. Each differentiated
polynomial therefore uses the first 180 terms of the shifted moment. -/
theorem accuracy (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 25) (hj : j ≤ m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) :
    |moment n x m j - series n m j 180 x| ≤ 5/10^24 ∧
    |deriv (fun u => moment n u m j) x - deriv (series n m j 181) x| ≤ 10/10^24 ∧
    |deriv (deriv (fun u => moment n u m j)) x - deriv (deriv (series n m j 182)) x| ≤ 20/10^24 := by
  have hn' : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hx : x ∈ band n := ⟨(neg_neg_of_pos (sqrt_pos.mpr hp)).trans_le hx₀,
    hx₁.trans_lt (Real.lt_sqrt_of_sq_lt (by linarith))⟩
  have hf (k : ℕ) (hk : k ≤ 29) : factor n k ≤ 2 := by
    have hk' : (k:ℝ) ≤ 29 := by exact_mod_cast hk
    unfold factor
    field_simp
    linarith
  refine ⟨(truncation hn' hx hx₀ hj 180).trans (tail180 hn (by omega) hj hx₀ hx₁),
    (deriv_truncation hn' hx hx₀ hj 180).trans ?_,(deriv₂_truncation hn' hx hx₀ hj 180).trans ?_⟩
  · exact (mul_le_mul (hf m (by omega))
      (tail180 hn (by omega : m+2 ≤ 29) (by omega : j+1 ≤ m+2) hx₀ hx₁)
      (by unfold radius;positivity) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul (mul_le_mul (hf m (by omega)) (hf (m+2) (by omega))
      (factor_pos _ _).le (by norm_num))
    (tail180 hn (by omega : m+4 ≤ 29) (by omega : j+2 ≤ m+4) hx₀ hx₁)
    (by unfold radius;positivity) (by norm_num)).trans (by norm_num)

end SphericalCovering.AngularLoss.Exterior.C14
