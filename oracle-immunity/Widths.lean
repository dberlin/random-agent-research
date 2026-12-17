module
public import LogForms
public import Space

@[expose] public section
noncomputable section
namespace Oracle.PH.Forms
open Real Filter Topology

theorem integer_gap {x : ℝ} (hx' : x ≤ 1/2) (z : ℤ) : x ≤ |x-z| := by
  by_cases hz : z ≤ 0
  · have h : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    exact le_trans (by linarith) (le_abs_self (x-z))
  · have h : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self ((z:ℝ)-x))

/-- Scaling by q and clearing the lcm gives a number in (0,1/2].
Its distance to every integer is at least itself, including zero. -/
theorem small {m : ℕ} (hm : 1 ≤ m)
    (hl : ((32*m).lcmUpto:ℝ) ≤ (9/2)^(32*m)) :
    ((m:ℝ)*2^m)*((32*m).lcmUpto:ℝ)*I (32*m) 0 ≤ 1/2 := by
  have hq : (m:ℝ)*2^m ≤ 4^m := by
    have h : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hpos : 0 < ((32*m).lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  calc
    (m:ℝ)*2^m*((32*m).lcmUpto:ℝ)*I (32*m) 0 ≤ 4^m*(9/2)^(32*m)*(2*(1/5)^(32*m)) := by
      refine (mul_le_mul_of_nonneg_left (upper (32*m)) (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul hq hl hpos.le (by positivity)) (by positivity)
    _ = 2*(4*((9/2)*(1/5))^32)^m := by rw [mul_pow,← pow_mul,mul_pow]; ring
    _ ≤ 1/2 := by
      have h : (4:ℝ)*((9/2)*(1/5))^32 ≤ 1/4 := by norm_num
      have hh := pow_le_of_le_one (by positivity) (h.trans (by norm_num : (1:ℝ)/4 ≤ 1))
        (show m ≠ 0 by omega)
      exact (mul_le_mul_of_nonneg_left (hh.trans h) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem precise {m : ℕ} (hm : 1 ≤ m) :
    2 * 6^(32*m) * (1/2:ℝ)^(256*m) < (1/6)^(32*m+1) := by
  rw [pow_succ,pow_mul,pow_mul,pow_mul]
  have h : (6:ℝ)^32*(1/2)^256 ≤ (1/6)^32*(1/24) := by norm_num
  have h' := pow_le_pow_left₀ (by positivity) h m
  rw [mul_pow,mul_pow] at h'
  have h₁ := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/24) (by norm_num : (1:ℝ)/24 ≤ 1)
    (show m ≠ 0 by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (((1:ℝ)/6)^32)^m by positivity)
  nlinarith only [h',h₂,show (0:ℝ) < ((1/6:ℝ)^32)^m by positivity]

theorem separation {m : ℕ} (hm : 1 ≤ m)
    (hl : ((32*m).lcmUpto:ℝ) ≤ (9/2)^(32*m)) (p : ℕ) :
    ((m:ℝ)*2^m)*(1/2:ℝ)^(256*m) < |(m:ℝ)*2^m*log 2-p| := by
  let n := 32*m
  let q := (m:ℝ)*2^m
  let L := (n.lcmUpto:ℝ)
  have hL : 0 < L := by unfold L; exact_mod_cast Nat.lcmUpto_pos _
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨a,b,he,ha⟩ := linear n n 0 (by omega)
  have ha' : |(a:ℝ)| ≤ 2*6^n*L := by unfold L; exact_mod_cast ha
  have hgap : q*L*I n 0 ≤ |(a:ℝ)*(q*log 2-p)| := by
    have h := integer_gap (small hm hl)
      (a*p+(m:ℤ)*2^m*b)
    push_cast at h
    have heq : q*L*I n 0 - ((a:ℝ)*p+(m:ℝ)*2^m*b) = (a:ℝ)*(q*log 2-p) := by
      change L*I n 0 = (a:ℝ)*log 2 + b at he
      rw [mul_assoc q,he]; unfold q; ring
    rwa [heq] at h
  rw [abs_mul] at hgap
  by_contra! h
  have hu := hgap.trans (mul_le_mul ha' h (abs_nonneg _) (by positivity))
  have hlo := mul_le_mul_of_nonneg_left (lower n) (mul_pos hq hL).le
  have hh := mul_lt_mul_of_pos_left (precise hm) (mul_pos hq hL)
  change q*L*(2*6^n*(1/2)^(256*m)) < q*L*(1/6)^(n+1) at hh
  change q*L*I n 0 ≤ 2*6^n*L*(q*(1/2)^(256*m)) at hu
  linarith only [hlo,hh,hu]

def partialLog (n : ℕ) : ℝ := (logSum n).1 / ((logSum n).2:ℝ)

theorem partial_eq (n : ℕ) : partialLog n =
    ∑ i ∈ Finset.range n, (1/2:ℝ)^(i+1) / ((i:ℝ)+1) := by
  induction n with
  | zero => simp [partialLog,logSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    have hb : 0 < ((logSum n).2:ℝ) := by exact_mod_cast (sum_sizes n).1
    simp only [partialLog,logSum,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,div_pow,one_pow]
    field_simp

theorem partial_error (n : ℕ) : |partialLog n - log 2| ≤ (1/2:ℝ)^n := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by norm_num) n
  rw [← partial_eq,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv,← sub_eq_add_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),pow_succ] at h
  exact h.trans_eq (by ring)

theorem floor_close {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : |x-y| ≤ ε)
    (h : ∀ p : ℕ, ε < |y-p|) : ⌊x⌋₊ = ⌊y⌋₊ := by
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.floor_le hy
  apply le_antisymm
  · apply Nat.le_floor
    by_contra! h'
    have h₃ := h ⌊x⌋₊
    rw [abs_of_neg (by linarith)] at h₃
    linarith [(abs_sub_le_iff.mp he).1]
  · apply Nat.le_floor
    have h₃ := h ⌊y⌋₊
    rw [abs_of_nonneg (by linarith)] at h₃
    linarith [(abs_sub_le_iff.mp he).2]

theorem div_floor (a b : ℕ) (hb : 0 < b) : a/b = ⌊(a:ℝ)/b⌋₊ := by
  apply le_antisymm (Nat.le_floor Nat.cast_div_le)
  apply (Nat.le_div_iff_mul_le hb).mpr
  have h := (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mp
    (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/b))
  exact_mod_cast h

theorem fan_floor (m s : ℕ) : fan m s = ⌊(s:ℝ)*2^m*partialLog (terms m s)⌋₊ := by
  simp only [fan,partialLog]
  rw [div_floor _ _ (sum_sizes _).1]
  push_cast
  rw [mul_div_assoc]

theorem exact_inner_width : ∀ᶠ m : ℕ in atTop, fan m m = ⌊(m:ℝ)*2^m*log 2⌋₊ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp lcm_bound
  filter_upwards [eventually_ge_atTop (N+2)] with m hm
  rw [fan_floor,terms,ite_eq_right (by omega)]
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  apply floor_close (by unfold partialLog; positivity) (by positivity) _
    (separation (by omega : 1 ≤ m) (hN _ (by omega)))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*2^m)]
  exact mul_le_mul_of_nonneg_left (partial_error _) (by positivity)

#print axioms exact_inner_width
end Oracle.PH.Forms
end
