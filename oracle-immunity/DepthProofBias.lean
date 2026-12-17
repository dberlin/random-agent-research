module
public import Endpoint

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Real Filter

def δ (m : ℕ) : ℝ := (1/2)^m

theorem δpos (m : ℕ) : 0 < δ m := by unfold δ; positivity

theorem δmul (m : ℕ) : 2^m * δ m = 1 := by
  rw [δ,← mul_pow]; norm_num

theorem δmono {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem δone (m : ℕ) : δ m ≤ 1 := by simpa [δ] using δmono (Nat.zero_le m)

theorem δsmall (d : ℕ) : ∀ᶠ m : ℕ in atTop, ((m:ℝ)+2)^d * δ m ≤ 1/2 := by
  obtain ⟨N,hN⟩ := power_growth d 1 (by decide)
  filter_upwards [eventually_ge_atTop N] with m hm
  have e : 2 * ((m:ℝ)+2)^d ≤ 2^m := by exact_mod_cast (by simpa using hN m hm : 2*(m+2)^d ≤ 2^m)
  linarith only [δmul m,mul_le_mul_of_nonneg_right e (δpos m).le]

def spike (m : ℕ) : ℕ → ℝ
  | 0 => δ m
  | j+1 => (1-spike m j) ^ midWidth m

theorem spike_unit (m j : ℕ) : 0 ≤ spike m j ∧ spike m j ≤ 1 := by
  induction j with
  | zero => exact ⟨(δpos m).le,δone m⟩
  | succ j ih =>
    rw [spike]
    exact ⟨pow_nonneg (by linarith) _,pow_le_one₀ (by linarith) (by linarith)⟩

theorem log_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |log (1-x) + x| ≤ 2*x^2 := by
  have e := abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg hx]; linarith) 1
  rw [abs_of_nonneg hx] at e
  simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one] at e
  rw [add_comm]
  refine e.trans ((div_le_iff₀ (by linarith : 0 < 1-x)).mpr ?_)
  change x^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg x)]

theorem pow_error {x y z : ℝ} (n : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hz : (n:ℝ)*(2*x^2) + |y - n*x| ≤ z) (hz' : z ≤ 1) :
    |(1-x)^n - exp (-y)| ≤ exp (-y) * (2*z) := by
  have e : |(n:ℝ)*log (1-x)+y| ≤ z := by
    rw [show (n:ℝ)*log (1-x)+y = n*(log (1-x)+x)+(y-n*x) by ring]
    refine (abs_add_le ..).trans (le_trans ?_ hz)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact add_le_add (mul_le_mul_of_nonneg_left (log_error hx hx') (Nat.cast_nonneg n)) le_rfl
  have h := (abs_exp_sub_one_le (e.trans hz')).trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have eq : (1-x)^n - exp (-y) = exp (-y) * (exp ((n:ℝ)*log (1-x)+y) - 1) := by
    rw [mul_sub,← exp_add,show -y + ((n:ℝ)*log (1-x)+y) = n*log (1-x) by ring,
      exp_nat_mul,exp_log (by linarith : 0 < 1-x),mul_one]
  rw [eq,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

theorem width_inner (m : ℕ) : midWidth m * δ m ≤ (m:ℝ) ∧
    |m*log 2 - midWidth m * δ m| ≤ δ m := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : (m:ℝ)*2^m*log 2 * δ m = m*log 2 := by linear_combination (m*log 2)*δmul m
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*2^m*log 2)) (δpos m).le
  have h' := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((m:ℝ)*2^m*log 2)) (δpos m)
  unfold midWidth
  constructor
  · nlinarith only [h,e,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem width_outer (m : ℕ) : topWidth m * δ m ≤ (2:ℝ) ∧
    |log 2 - topWidth m * δ m| ≤ 2*δ m := by
  let x := Forms.partialLog (2*m)
  have hx : 0 ≤ x := by unfold x Forms.partialLog; positivity
  have he := Forms.partial_error (2*m)
  have hh : |x-log 2| ≤ δ m := he.trans (δmono (by omega))
  have e : 2^m*x * δ m = x := by linear_combination x*δmul m
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2^m*x)) (δpos m).le
  have h' := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (2^m*x)) (δpos m)
  change (⌊2^m*x⌋₊:ℝ) * δ m ≤ 2 ∧ |log 2 - (⌊2^m*x⌋₊:ℝ) * δ m| ≤ 2*δ m
  rw [abs_le] at hh
  constructor
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),δone m]
  · rw [abs_le]; constructor <;> linarith

theorem lift_error {m n d : ℕ} {x y : ℝ} (hx : 0 ≤ x)
    (h : |x - δ m| ≤ δ m * (((m:ℝ)+2)^d * δ m))
    (hn : n * δ m ≤ (m:ℝ)+2) (hy : |y-n*δ m| ≤ 2*δ m)
    (hm : 32 ≤ m) (hs : ((m:ℝ)+2)^(d+3)*δ m ≤ 1/2) :
    |(1-x)^n - exp (-y)| ≤ exp (-y) * (((m:ℝ)+2)^(d+3)*δ m) := by
  let a : ℝ := m+2
  let t := δ m
  have ha : 32 ≤ a := by unfold a; exact_mod_cast (by omega : 32 ≤ m+2)
  have ht : 0 < t := δpos m
  have hd : 1 ≤ a^d := one_le_pow₀ (by linarith)
  have hsmall : a^d*t ≤ 1/2 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ a) (show d ≤ d+3 by omega)) ht.le).trans hs
  have he : |x-t| ≤ t*(a^d*t) := h
  have hx' : x ≤ 2*t := by nlinarith [abs_le.mp he]
  have hx'' : x ≤ 1/2 := hx'.trans (mul_le_mul_of_nonneg_left (δmono
    (show 2 ≤ m by omega)) (by norm_num : (0:ℝ) ≤ 2) |>.trans (by norm_num [δ]))
  change |(1-x)^n - exp (-y)| ≤ exp (-y) * (a^(d+3)*t)
  rw [show a^(d+3)*t = 2*(a^(d+3)*t/2) by ring]
  refine pow_error n hx hx'' ?_ (by change a^(d+3)*t ≤ 1/2 at hs; linarith)
  have hn' : n*t ≤ a := hn
  have h₁ : (n:ℝ)*(2*x^2) ≤ 8*a*t := calc
    _ ≤ n*(2*(2*t)^2) := by gcongr
    _ = 8*(n*t)*t := by ring
    _ ≤ _ := by gcongr
  have h₂ : |y-n*x| ≤ 2*t + a*(a^d*t) := calc
    _ = |y-n*t + n*(t-x)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add_le ..).trans (add_le_add hy ?_)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans (by rw [← mul_assoc]; gcongr)
  refine (add_le_add h₁ h₂).trans ?_
  have h₃ : 8*a + 2 + a*a^d ≤ a^(d+3)/2 := by
    rw [pow_add]
    have h₄ : 22*a ≤ a^3 := by nlinarith [mul_le_mul_of_nonneg_left (show 22 ≤ a^2 by nlinarith) (by linarith : 0 ≤ a)]
    nlinarith [mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ a^d),mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ a)]
  linarith only [mul_le_mul_of_nonneg_right h₃ ht.le]

theorem spike_close (j : ℕ) : ∀ᶠ m : ℕ in atTop,
    |spike m j - δ m| ≤ δ m * (((m:ℝ)+2)^(3*j)*δ m) := by
  induction j with
  | zero => filter_upwards with m; simp [spike,δ]
  | succ j ih =>
    filter_upwards [ih,eventually_ge_atTop 32,δsmall (3*j+3)] with m h hm hs
    have hδ := δpos m
    have e : exp (-(m*log 2)) = δ m := by
      rw [exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]; simp [δ]
    rw [spike,Nat.mul_succ]
    have hh := lift_error (spike_unit m j).1 h ((width_inner m).1.trans (by linarith))
      ((width_inner m).2.trans (by linarith)) hm hs
    rwa [e] at hh

theorem top_close (j : ℕ) : ∀ᶠ m : ℕ in atTop,
    |(1-spike m j)^topWidth m - 1/2| ≤ ((m:ℝ)+2)^(3*j+3)*δ m := by
  filter_upwards [spike_close j,eventually_ge_atTop 32,δsmall (3*j+3)] with m h hm hs
  have hh := lift_error (spike_unit m j).1 h ((width_outer m).1.trans (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    (width_outer m).2 hm hs
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),← one_div] at hh
  exact hh.trans (mul_le_of_le_one_left (mul_nonneg (by positivity) (δpos _).le) (by norm_num))

#print axioms top_close
end Oracle.PH.Depth
end
