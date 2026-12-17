module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget AdaptiveDivisorBounds

variable {A m k : ℕ}

lemma rate_bounds (A : ℕ) (hk : 8 ≤ k) : 0 < rate A k ∧ rate A k ≤ 1 := by
  have he : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold rate
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ he)) |>.trans (by norm_num)⟩

lemma size_sqrt (hk : 8 ≤ k) (hm : Large A m k) : 4 * √(m:ℝ) ≤ size A m k := by
  have hp := (rate_bounds A hk).1
  have he : (8:ℝ) ≤ k := by exact_mod_cast hk
  unfold Large at hm
  rw [show 4*k^2 = 2*k^2*2 by ring,pow_mul] at hm
  unfold size
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) he 2).trans hm)
    (Nat.cast_nonneg (α:=ℝ) m)]

private lemma log_rate (A : ℕ) (hk : 8 ≤ k) :
    log (2*exp 1/(rate A k)^(2*k^2)) = log 2 + 1 + 2*(k:ℝ)^2*(A*log 2 + 5*log k) := by
  have kp : 0 < k := by omega
  unfold rate
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp,
    log_pow,log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast; ring

lemma moment_log (A k : ℕ) :
    512*log (2*exp 1/(rate A k)^(2*k^2)) ≤ (moments A k:ℝ)*log 2 := by
  have h : 512*logb 2 (2*exp 1/(rate A k)^(2*k^2)) ≤ moments A k := Nat.le_ceil _
  unfold logb at h
  rw [← mul_div_assoc] at h
  exact (div_le_iff₀ (by positivity)).mp h

private lemma moments_range (hA : 64 ≤ A) (hk : 8 ≤ k) :
    512*(k:ℝ)^2*log k ≤ moments A k ∧ (moments A k:ℝ) ≤ 12000*k^2*(A+log k) := by
  have hl := (SieveModel.repetition_bounds hk).1
  have h1 : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have h2 : (64:ℝ) ≤ A := by exact_mod_cast hA
  have h3 := mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ))
  have h4 := mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (k:ℝ)^2*A by positivity)
  have h5 := mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ (k:ℝ)^2*A by positivity)
  have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (k:ℝ))
  constructor
  · have e := moment_log A k
    rw [log_rate A hk] at e
    nlinarith only [e,h1,h3,h4,h6,half_le_log_two,mul_le_mul_of_nonneg_left log_two_le
      (Nat.cast_nonneg (α:=ℝ) (moments A k))]
  · unfold moments logb
    rw [log_rate A hk,← mul_div_assoc]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    nlinarith only [h1,h3,h4,h5,h6,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ (k:ℝ)^2*log k by positivity)]

lemma moments_upper (hA : 64 ≤ A) (hk : 8 ≤ k) :
    (moments A k:ℝ) ≤ 10^6*(k:ℝ)^2*(A+log k) := by
  have hl := (SieveModel.repetition_bounds hk).1
  exact (moments_range hA hk).2.trans (by gcongr; norm_num)

lemma moments_bounds (hA : 64 ≤ A) (hk : 8 ≤ k) :
    512*(k:ℝ)^2*log k ≤ moments A k ∧ (moments A k:ℝ) ≤ 20000*A*k^2*log k := by
  have hl := (SieveModel.repetition_bounds hk).1
  have h1 : (64:ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨(moments_range hA hk).1,(moments_range hA hk).2.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left (show 3*((A:ℝ)+log k) ≤ 5*A*log k by nlinarith)
    (sq_nonneg (k:ℝ))]

lemma moments_large (hA : 64 ≤ A) (hk : 8 ≤ k) : 512 ≤ moments A k := by
  have h1 : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hl := (SieveModel.repetition_bounds hk).1
  exact_mod_cast (show (512:ℝ) ≤ moments A k from le_trans (by nlinarith) (moments_bounds hA hk).1)

private lemma huge (hA : 64 ≤ A) : 10^12*(A:ℝ)^2 ≤ (2:ℝ)^A := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A h ih =>
    have ha : (64:ℝ) ≤ A := by exact_mod_cast h
    rw [pow_succ (2:ℝ) A,Nat.cast_succ]
    nlinarith

private lemma rate_fit (hA : 64 ≤ A) (hk : 8 ≤ k) :
    10^6*A*k*moments A k*rate A k ≤ 1 := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have hh := (moments_bounds hA hk).2
  have he : log k ≤ (k:ℝ) := by linarith [log_le_sub_one_of_pos kp]
  unfold rate
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (A:ℝ)*k by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ (A:ℝ)^2*k^3 by positivity),
    mul_le_mul_of_nonneg_right (huge hA) (show 0 ≤ (k:ℝ)^5 by positivity),
    mul_le_mul_of_nonneg_left hk' (show 0 ≤ (A:ℝ)^2*k^4 by positivity),
    show 0 ≤ (A:ℝ)^2*k^4 by positivity]

lemma bits_bounds (hA : 64 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) :
    256*A*moments A k*bits A m k ≤ m ∧ m ≤ 512*A*moments A k*bits A m k := by
  have hh := moments_large hA hk
  have hp : 0 < 256*A*moments A k := by
    have : 0 < A := by omega
    have : 0 < moments A k := by omega
    positivity
  have he : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨rp,ru⟩ := rate_bounds A hk
  have h1 : (1:ℝ) ≤ m * rate A k := by
    apply le_trans ((show (1:ℝ) ≤ (k:ℝ)^2 from one_le_pow₀ he).trans hm)
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one rp.le ru (by positivity)) (by positivity)
  have h2 : 256*A*moments A k ≤ m := by
    suffices (256:ℝ)*A*moments A k ≤ m by exact_mod_cast this
    apply le_of_mul_le_mul_right _ rp
    nlinarith only [h1,rate_fit hA hk,mul_le_mul_of_nonneg_right he
      (show 0 ≤ (A:ℝ)*moments A k*rate A k by positivity),
      show 0 ≤ (A:ℝ)*moments A k*rate A k by positivity]
  have h3 : 1 ≤ bits A m k := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h2)
  have h4 := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (bits A m k))
  exact ⟨Nat.mul_div_le _ _,by nlinarith only [h4,Nat.mul_le_mul_left (256*A*moments A k) h3]⟩

lemma narrow_low (hA : 64 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) :
    1000 * moments A k * (m:ℝ) * (rate A k)^2 < (low A m k:ℝ)+1 := by
  have hp : 0 < A*k^2 := by
    have : 0 < A := by omega
    positivity
  have hl := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (low A m k))
  have hd : (m:ℝ) < 512*A*moments A k*(((low A m k:ℝ)+1)*(A*k^2)) := by
    have hp' : 0 < 512*A*moments A k := by
      have : 0 < A := by omega
      have : 0 < moments A k := lt_of_lt_of_le (by decide) (moments_large hA hk)
      positivity
    exact_mod_cast lt_of_le_of_lt (bits_bounds hA hk hm).2 (Nat.mul_lt_mul_of_pos_left hl hp')
  have hr := (rate_bounds A hk).1
  have hh := moments_large hA hk
  have ha : 0 < A := by omega
  have h0 : 0 < moments A k := by omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 512*(A:ℝ)^2*moments A k*k^2 by positivity)
  nlinarith only [hd,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (rate_fit hA hk) 2) (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

lemma scale_bounds (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m) :
    1000*log m ≤ low A m k ∧ (log m)^10 ≤ size A m k ∧ depth A m k ≤ m/100 ∧
    m+3 ≤ 1024*A*moments A k*bits A m k := by
  have ha : 64 ≤ A := by omega
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at hl
  have he : (log m)^10 ≤ exp (log m / 2) := by
    have ht : (log m)^10 ≤ (exp (log m / 40))^20 := by
      rw [show 20 = 2*10 by decide,pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ log m / 40 + 1)
        (add_one_le_exp (log m / 40)) 2,mul_le_mul_of_nonneg_right hl
          (show 0 ≤ log m by positivity)]
    rwa [← exp_nat_mul,show ((20:ℕ):ℝ)*(log m/40) = log m / 2 by push_cast;ring] at ht
  have hs : (log m)^10 ≤ size A m k := by
    refine he.trans (le_trans ?_ (size_sqrt hk hm))
    exact le_trans (le_of_sq_le_sq (by rw [sq,← exp_add,add_halves,exp_log (by positivity),
      sq_sqrt (by positivity)]) (sqrt_nonneg (m:ℝ))) (by linarith [sqrt_nonneg (m:ℝ)])
  obtain ⟨hu,hd⟩ := bits_bounds ha hk hm
  have hh := moments_large ha hk
  refine ⟨?_,hs,(Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr ?_,?_⟩
  · obtain ⟨rp,ru⟩ := rate_bounds A hk
    have hr : size A m k ≤ (m:ℝ)*(rate A k)^2 := by
      unfold size
      have hp := pow_le_pow_of_le_one rp.le ru (show 2 ≤ 2*k^2 by nlinarith)
      linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) m),
        show 0 ≤ (m:ℝ)*(rate A k)^2 by positivity]
    have h1 : (512:ℝ) ≤ moments A k := by exact_mod_cast hh
    have h2 : log m ≤ (log m)^10 := le_self_pow₀ (by linarith) (by decide)
    nlinarith only [h2,hl,hs,hr,narrow_low ha hk hm,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (m:ℝ)*(rate A k)^2 by positivity)]
  · unfold depth
    nlinarith only [hu,Nat.mul_le_mul_left (A*bits A m k) hh,Nat.zero_le (A*bits A m k)]
  · have h3 : 3 ≤ m := by
      exact_mod_cast (show (3:ℝ) ≤ m by linarith [log_le_sub_one_of_pos (show (0:ℝ)<m by positivity)])
    linarith only [hd,h3]

lemma moments_log_upper (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m) :
    (moments A k:ℝ) ≤ 2048 * log m := by
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at hl
  have hr := (rate_bounds A hk).1
  have he : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h1 : (1:ℝ) ≤ m * ((rate A k)^(2*k^2))^2 := by
    rw [← pow_mul,show 2*k^2*2 = 4*k^2 by ring]
    exact (one_le_pow₀ he).trans hm
  have h2 := log_le_log (by norm_num) h1
  rw [log_one,log_mul (by positivity) (by positivity),log_pow] at h2
  push_cast at h2
  have hu : 512*logb 2 (2*exp 1/(rate A k)^(2*k^2)) ≤ 2048 * log m - 1 := by
    unfold logb
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    nlinarith only [h2,hl,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ log m by positivity)]
  exact (Nat.cast_le.mpr (Nat.ceil_mono hu) : (moments A k:ℝ) ≤ _).trans
    ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 2048 * log m - 1)).le.trans (by linarith))

#print axioms moments_log_upper
#print axioms scale_bounds
#print axioms size_sqrt
#print axioms moments_bounds
#print axioms bits_bounds
end LeastPrimeBitBounds.Narrow
