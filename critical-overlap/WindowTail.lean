module
public import ClippedOverlap
public import PeakVisits

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset Filter
open scoped Classical Topology

/-- Truncate only to keep the split time valid for short words. -/
def windowTime (n : ℕ) : Time n :=
  ⟨min n ⌈(logLength n)^8⌉₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

def windowShift (n : ℕ) : ℝ := 25 * log (logLength n)

lemma windowTime_eventually : ∀ᶠ n : ℕ in atTop,
    (windowTime n).val = ⌈(logLength n)^8⌉₊ ∧ 2 * (windowTime n).val ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim := (tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop 5, hlim.eventually_le_const (by norm_num : (0:ℝ) < 1/4)]
    with n hn hl
  simp only [Function.comp_apply, one_mul, add_zero] at hl
  have hk : 2 * ⌈(logLength n)^8⌉₊ ≤ n := by
    have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
    have h8 : (logLength n)^8 ≤ 1/4 * (n+1:ℝ) := (div_le_iff₀ (by positivity)).mp hl
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (logLength n)^8 by positivity)
    exact_mod_cast (show 2 * (⌈(logLength n)^8⌉₊:ℝ) ≤ n by linarith only [h5,h8,hc])
  simpa only [windowTime, min_eq_right (show ⌈(logLength n)^8⌉₊ ≤ n by omega), true_and] using hk

private lemma windowTime_le {n : ℕ} (hl : 1 ≤ logLength n) :
    ((windowTime n).val:ℝ) ≤ 2 * (logLength n)^8 := by
  have hk : (windowTime n).val ≤ ⌈(logLength n)^8⌉₊ := min_le_right _ _
  refine (Nat.cast_le.mpr hk).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  linarith only [one_le_pow₀ (n := 8) hl]

private lemma windowShift_bound {n : ℕ} (hl : 1 ≤ logLength n) :
    (logLength n)^8 * exp (-windowShift n) ≤ 1 / logLength n := by
  have hp := zero_lt_one.trans_le hl
  have he : windowShift n = log ((logLength n)^25) := by
    rw [windowShift, log_pow]; norm_num
  rw [he, exp_neg, exp_log (by positivity), le_div_iff₀ hp, mul_right_comm,
    mul_inv_le_iff₀ (by positivity), one_mul, ← pow_succ]
  exact pow_le_pow_right₀ hl (by decide)

private lemma sqrt_exp_bound (n : ℕ) : exp (-logLength n) * √(n:ℝ) ≤ 1 := by
  rw [logLength, exp_neg, exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_one,
    sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The multiplicative loss in the lower half of `clipped_overlap` vanishes. -/
theorem window_cost_tendsto : Tendsto (fun n : ℕ =>
    (windowTime n).val * exp (-windowShift n) + (n+1:ℝ) * exp (-3 * logLength n))
    atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop 3)
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [logLength_tendsto.eventually_ge_atTop 1] with n hl
  have h₁ := (mul_le_mul_of_nonneg_right (windowTime_le hl) (exp_pos (-windowShift n)).le)
  rw [mul_assoc] at h₁
  have h₂ : (n+1:ℝ) * exp (-3 * logLength n) ≤ 1 / logLength n := by
    have he : -3 * logLength n = -log ((n+1:ℝ)^3) := by
      rw [logLength, log_pow]; push_cast; ring
    rw [he, exp_neg, exp_log (by positivity), le_div_iff₀ (zero_lt_one.trans_le hl),
      mul_right_comm, mul_inv_le_iff₀ (by positivity), one_mul]
    have ht : logLength n ≤ (n+1:ℝ)^2 := (log_le_self (by positivity)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (windowShift_bound hl)
    (by norm_num))) h₂).trans_eq (by ring)

/-- A shorter observation with more initial headroom contains every surviving path. -/
lemma Walk.survive_prefix_le {α : Type} [Fintype α] (p : Walk α) {m n : ℕ}
    (hm : m ≤ n) {h H : ℝ} (hh : h ≤ H) : p.survive n h ≤ p.survive m H := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [survive, avg, ← Equiv.sum_comp (Fin.appendEquiv m b), Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  rw [← p.avg_const b (p.alive m H x), avg, mul_sum]
  refine sum_le_sum fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) * p.alive (m+b) h (Fin.append x y) ≤ _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.nonneg _)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.nonneg _)
  have ha (hs : p.above (m+b) h (Fin.append x y)) : p.above m H x := by
    intro t
    have he := hs ⟨t.val, by omega⟩
    have hlt (i : Fin b) : ¬ m + i.val < t.val := by omega
    simp only [sum_filter, Fin.sum_univ_add] at he
    simp [hlt] at he
    rw [sum_filter]
    exact he.trans (by gcongr)
  unfold alive
  split_ifs with hs hx <;> first | exact le_rfl | exact zero_le_one | exact (hx (ha hs)).elim

namespace CriticalSource
variable (s : CriticalSource)

/-- The full and fresh survival masses have a common square-root scale up to
an eighth power of the logarithm, without an ordering assumption on the bias. -/
theorem window_survival_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let l := logLength n
    let k := (windowTime n).val
    let q := s.walk.survive n (l^2)
    let v := s.walk.survive (n-k) (l^2 + k * |log (1-s.a)|)
    c ≤ q * √(n:ℝ) ∧ q ≤ v ∧ v * √(n:ℝ) ≤ C * l^8 := by
  obtain ⟨c,_,hc,_,hlow⟩ := s.walk.survival_order
  obtain ⟨C,hC,hup⟩ := s.walk.half_line_succ
  let B := |log (1-s.a)|
  have hb : 0 ≤ B := abs_nonneg _
  refine ⟨c,2*C*(2+2*B),hc,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, logLength_tendsto.eventually_ge_atTop 1,
    windowTime_eventually] with n hn hl hk
  let l := logLength n
  let k := (windowTime n).val
  let H := l^2 + k*B
  have hq : c ≤ s.walk.survive n (l^2) * √(n:ℝ) := (hlow n hn).1.trans
    (mul_le_mul_of_nonneg_right (s.walk.survive_prefix_le le_rfl (sq_nonneg _)) (sqrt_nonneg _))
  have hqv : s.walk.survive n (l^2) ≤ s.walk.survive (n-k) H :=
    s.walk.survive_prefix_le (Nat.sub_le _ _) (le_add_of_nonneg_right (by positivity))
  refine ⟨hq,hqv,?_⟩
  have hv := (pos_of_mul_pos_left (hc.trans_le hq) (sqrt_nonneg _)).le.trans hqv
  have hs : √(n:ℝ) ≤ 2 * √((n-k:ℕ)+1:ℝ) := by
    have hkn : n ≤ 2 * (n-k) := by have : 2*k ≤ n := hk.2; omega
    have hr : (n:ℝ) ≤ 2 * (n-k:ℕ) := by exact_mod_cast hkn
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
    linarith only [hr,Nat.cast_nonneg (α := ℝ) (n-k)]
  have hH : 1 + H ≤ (2+2*B) * l^8 := by
    unfold H l
    linarith only [one_le_pow₀ (n := 8) hl, pow_le_pow_right₀ hl (by decide : 2 ≤ 8),
      mul_le_mul_of_nonneg_right (windowTime_le hl) hb]
  calc
    _ ≤ s.walk.survive (n-k) H * (2 * √((n-k:ℕ)+1:ℝ)) := mul_le_mul_of_nonneg_left hs hv
    _ = 2 * (s.walk.survive (n-k) H * √((n-k:ℕ)+1:ℝ)) := by ring
    _ ≤ 2 * (C * ((2+2*B)*l^8)) := mul_le_mul_of_nonneg_left
      ((hup (n-k) H (by unfold H; positivity)).trans (mul_le_mul_of_nonneg_left hH hC.le))
      (by norm_num)
    _ = _ := by ring

/-- The additive upper tail is negligible on the overlap scale. -/
theorem window_tail_tendsto : Tendsto (fun n : ℕ =>
    let l := logLength n
    let k := (windowTime n).val
    √(n:ℝ) / l * (exp (-windowShift n) *
      s.walk.survive (n-k) (l^2 + k * |log (1-s.a)|) + exp (-l))) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,h⟩ := s.window_survival_bounds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop (C+1))
  · filter_upwards [h] with n hn
    have hv := (pos_of_mul_pos_left (hc.trans_le hn.1) (sqrt_nonneg _)).le.trans hn.2.1
    have hl := logLength_nonneg n
    dsimp only
    positivity
  filter_upwards [h, logLength_tendsto.eventually_ge_atTop 1] with n hn hl
  have ht := (windowShift_bound hl).trans ((div_le_one (zero_lt_one.trans_le hl)).mpr hl)
  dsimp only
  rw [div_mul_eq_mul_div, mul_comm (√(n:ℝ)), add_mul, mul_assoc]
  apply div_le_div_of_nonneg_right _ (logLength_nonneg n)
  refine add_le_add ((mul_le_mul_of_nonneg_left hn.2.2 (exp_pos _).le).trans ?_) (sqrt_exp_bound n)
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right hC.le ht

/-- The deterministic right side of `height_error`, divided by `logLength`,
vanishes. Its absolute shift term is the same for either clipped height. -/
theorem window_height_error_tendsto : Tendsto (fun n : ℕ =>
    let l := logLength n
    let k := (windowTime n).val
    let q := s.walk.survive n (l^2)
    (log (s.walk.survive (n-k) (l^2 + k * |log (1-s.a)|) / q) +
      |windowShift n| + exp (-l) / q) / l) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,h⟩ := s.window_survival_bounds
  have upper := (logLength_tendsto.const_div_atTop (log (C/c) + 1/c)).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logLength_tendsto).const_mul 33)
  rw [mul_zero,add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [h] with n hn
    have hq := pos_of_mul_pos_left (hc.trans_le hn.1) (sqrt_nonneg _)
    have hr := log_nonneg ((one_le_div hq).mpr hn.2.1)
    exact div_nonneg (add_nonneg (add_nonneg hr (abs_nonneg _))
      (div_nonneg (exp_pos _).le hq.le)) (logLength_nonneg n)
  filter_upwards [h, eventually_gt_atTop 0, logLength_tendsto.eventually_ge_atTop 1]
    with n hn hn0 hl
  let l := logLength n
  let k := (windowTime n).val
  let q := s.walk.survive n (l^2)
  let v := s.walk.survive (n-k) (l^2 + k * |log (1-s.a)|)
  have hs : 0 < √(n:ℝ) := by positivity
  have hq : 0 < q := pos_of_mul_pos_left (hc.trans_le hn.1) hs.le
  have hv : 0 < v := hq.trans_le hn.2.1
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hr : log (v / q) ≤ log (C/c) + 8 * log l := by
    have he : v / q ≤ C/c * l^8 := by
      rw [← mul_div_mul_right v q hs.ne', div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hn.2.2 hc hn.1
    refine (log_le_log (by positivity) he).trans_eq ?_
    rw [log_mul (by positivity) (by positivity), log_pow]; norm_num
  have ht : exp (-l) / q ≤ 1/c := by
    rw [← mul_div_mul_right _ q hs.ne']
    exact div_le_div₀ zero_le_one (sqrt_exp_bound n) hc hn.1
  have hd : |windowShift n| = 25 * log l := abs_of_nonneg (mul_nonneg (by norm_num) (log_nonneg hl))
  change (log (v/q) + |windowShift n| + exp (-l)/q) / l ≤
    (log (C/c) + 1/c) / l + 33 * (log l / l)
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hr,ht,hd]) hl0.le

end CriticalSource
end
end CriticalOverlap
