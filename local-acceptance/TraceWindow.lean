import TraceTransport

noncomputable section
namespace LocalAcceptance.Sparse
open Real Finset
variable {m d C : ℕ} {s : Scale}

theorem tuple_bounds (h : window m d C s) :
    let t := (s.b + s.a - 1) / s.a
    0 < t ∧ t ≤ C ∧ s.b ≤ t*s.a ∧ t*s.a ≤ 2*s.b := by
  let t := (s.b + s.a - 1) / s.a
  obtain ⟨hp,ho,hu,_⟩ := h
  have le : t*s.a ≤ s.b+s.a-1 := Nat.div_mul_le_self ..
  have lt : s.b+s.a-1 < (t+1)*s.a := Nat.div_lt_iff_lt_mul hp |>.mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at lt
  have tl : t ≤ C := by
    by_contra! hh
    have := Nat.mul_le_mul_right s.a (show C+1 ≤ t from hh)
    rw [Nat.add_mul,one_mul] at this
    omega
  have pt : 0 < t := Nat.pos_of_mul_pos_right (show 0 < t*s.a by omega)
  exact ⟨pt,tl,show s.b ≤ t*s.a by omega,show t*s.a ≤ 2*s.b by omega⟩

private theorem loss_budget (hm : 2 ≤ m) (hc : 4096 ≤ C) (h : window m d C s)
    {t : ℕ} (pt : 0 < t) (ht : t ≤ C) :
    (4*(t:ℝ)+1)*log 2 + 24*t*log m ≤ (s.b:ℝ)/64 * log 2 := by
  let L := Nat.clog 2 m
  have pos : 1 ≤ L := Nat.clog_pos (by decide) hm
  have num : 64*(4*t+1+24*t*L) ≤ s.b := by
    have keep : 4096*t*L ≤ C^2*L := Nat.mul_le_mul_right L (by rw [sq]; exact Nat.mul_le_mul hc ht)
    have base : t ≤ t*L := Nat.le_mul_of_pos_right _ pos
    have big : C^2*L ≤ s.b := h.2.2.2.1
    rw [mul_assoc 4096] at keep
    rw [mul_assoc 24]
    omega
  have hl : log m ≤ L * log 2 := by
    have e : (m:ℝ) ≤ 2^L := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
    simpa only [log_pow] using log_le_log (by positivity) e
  have nr : 64*(4*(t:ℝ)+1+24*t*L) ≤ s.b := by exact_mod_cast num
  linarith only [mul_le_mul_of_nonneg_right nr (show 0 ≤ log 2 by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 24*(t:ℝ) by positivity)]

theorem absorb_trace (hm : 2 ≤ m) (hc : 4096 ≤ C) (h : window m d C s)
    {t : ℕ} (pt : 0 < t) (ht : t ≤ C) (hta : t*s.a ≤ 2*s.b) :
    ((2:ℝ)^(s.b/64))^2 * (2^(4*t) *
      ((2:ℝ)^m * exp (2*((t:ℝ)*s.a+s.b)*log 2) * exp (24*t*log m) *
        (exp (-(s.b/8*log 2)) + exp (((s.b:ℝ)-d)*log 2)))) ≤
      (2:ℝ)^m * (2^s.b * (s.r:ℝ)^t)^2 := by
  have lr : 2*s.b ≤ d := (Nat.mul_le_mul_right _ (show 2 ≤ C by omega)).trans h.2.2.2.2.1
  have e : exp (((s.b:ℝ)-d)*log 2) ≤ exp (-(s.b/8*log 2)) := by
    rw [exp_le_exp]
    have h0 : 2*(s.b:ℝ) ≤ d := by exact_mod_cast lr
    linarith only [mul_le_mul_of_nonneg_right h0 (show 0 ≤ log 2 by positivity),
      show 0 ≤ (s.b:ℝ) * log 2 by positivity]
  have hr := h.2.2.2.2.2.2
  have hrp : 0 < s.r := Nat.pos_of_ne_zero (by intro he; rw [he] at hr; simp at hr)
  have row : 255*(s.a:ℝ)*log 2 ≤ 256*log s.r := by
    have r : (2:ℝ)^(255*s.a) ≤ (s.r:ℝ)^256 := by exact_mod_cast hr
    have l := log_le_log (by positivity) r
    rw [log_pow,log_pow] at l; push_cast at l; exact l
  have ab : (t:ℝ)*s.a ≤ 2*s.b := by exact_mod_cast hta
  have fl : ((s.b/64:ℕ):ℝ) ≤ (s.b:ℝ)/64 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self s.b 64
  have aux : exp (-(s.b/8*log 2)) + exp (((s.b:ℝ)-d)*log 2) ≤
      2 * exp (-(s.b/8*log 2)) := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left aux (by positivity)) (by positivity)) (by positivity))
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul,log_pow,log_exp]
  push_cast
  linarith only [loss_budget hm hc h pt ht,
    mul_le_mul_of_nonneg_right row (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right ab (show 0 ≤ log 2 by positivity),
    mul_le_mul_of_nonneg_right fl (show 0 ≤ log 2 by positivity),
    show 0 ≤ (s.b:ℝ)*log 2 by positivity]

#print axioms absorb_trace
end LocalAcceptance.Sparse
