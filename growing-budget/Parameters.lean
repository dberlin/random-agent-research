module

public import FullWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset Filter

/-- Arithmetic parameters in the lifted matrix. -/
def copies (a b : ℕ) := ⌈(b:ℝ) / a⌉₊
def binExp (m t h : ℕ) := m / (16*t*h)
def bin (d : ℕ) := primeBin (2^(d-1))

lemma cap_pos {K : ℝ} (hk : 1 ≤ K) : 1 ≤ cap K := by
  have hp : 0 < K+1 := by linarith
  unfold cap D
  exact Nat.one_le_of_lt (by positivity)

lemma range_lower {K : ℝ} {s : Scale} (hk : 1 ≤ K) (hr : InRange K s) :
    1024 * (s.H:ℝ) ≤ -log s.p := by
  have hp : 1 ≤ s.H := hr.1.symm ▸ cap_pos hk
  have pow (H : ℕ) (hh : 1 ≤ H) : 4096 * (H:ℝ) ≤ (4096:ℝ)^H := by
    induction H, hh using Nat.le_induction with
    | base => norm_num
    | succ H hH ih =>
      have h : (1:ℝ) ≤ H := by exact_mod_cast hH
      rw [pow_succ]; push_cast; linarith
  have eq : exp (12 * (s.H:ℝ) * log 2) = (4096:ℝ)^s.H := by
    rw [mul_comm (12:ℝ),mul_assoc,exp_nat_mul,show (12:ℝ) = (12:ℕ) by norm_num,
      exp_nat_mul,exp_log (by norm_num)]
    norm_num
  have lo := hr.2.1
  rw [eq] at lo
  nlinarith only [pow s.H hp,lo,mul_le_mul_of_nonneg_left half_le_log_two
    (show 0 ≤ (4096:ℝ)^s.H by positivity)]

lemma range_upper {K : ℝ} {s : Scale} {m : ℕ} (hk : 1 ≤ K) (hr : InRange K s)
    (hm : tower K < (m:ℝ)) : 8 * (-log s.p) ≤ log m := by
  have hp : (1:ℝ) ≤ s.H := by rw [hr.1]; exact_mod_cast cap_pos hk
  have l := log_le_log (show 0 < tower K from exp_pos _) hm.le
  unfold tower at l
  rw [log_exp,← hr.1] at l
  have e : 8 * exp (12 * (s.H:ℝ) * log 2) ≤ exp (15 * (s.H:ℝ) * log 2) := by
    have he : (8:ℝ) = exp ((3:ℕ) * log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]; norm_num
    rw [he,← exp_add,exp_le_exp]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ log 2 by positivity)]
  nlinarith only [l,hr.2.2,mul_le_mul_of_nonneg_right e (show 0 ≤ log 2 by positivity)]

lemma exp_cubic {z : ℝ} (hz : 1024 ≤ z) : 2^53 * z^3 ≤ exp z := by
  have hp : 0 < z := by linarith
  have h := log_le_sub_one_of_pos (show 0 < z / 8 by positivity)
  rw [log_div hp.ne' (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast at h ⊢
  linarith [log_two_le]

namespace Scale
variable {m : ℕ} {K : ℝ} {s : Scale} {A B : Finset (Fin m)}

lemma h_pos (s : Scale) : 1 ≤ s.h := by
  have hx := s.x_nonneg
  unfold h
  exact Nat.one_le_of_lt (by positivity)

lemma h_upper (hk : 1 ≤ K) (hr : InRange K s) : (s.h:ℝ) ≤ 2^14*(-log s.p) := by
  have hH : (1:ℝ) ≤ s.H := by rw [hr.1]; exact_mod_cast cap_pos hk
  have hL := range_lower hk hr
  have hx := s.x_nonneg
  have he := Nat.ceil_lt_add_one (show 0 ≤ 512*(1+s.x) / log 2 by positivity)
  have hh : (s.h:ℝ) - 1 ≤ 512*(1+s.x) / log 2 := by unfold h; linarith
  rw [le_div_iff₀ (by positivity : 0 < log 2)] at hh
  unfold x at hh
  nlinarith only [hh,hH,hL,log_two_le,
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) s.h),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) s.H)]

lemma Admissible.large (ha : s.Admissible A B) (hk : 1 ≤ K) (hr : InRange K s)
    (hm : tower K < (m:ℝ)) : exp (log m / 2) ≤ (A.card:ℝ) := by
  have pm : 0 < (m:ℝ) := (show 0 < tower K from exp_pos _).trans hm
  apply le_trans _ ha.lower
  rw [← log_le_log_iff (exp_pos _) (mul_pos (mul_pos (exp_pos _) s.pos) pm),log_exp,
    log_mul (mul_pos (exp_pos _) s.pos).ne' pm.ne',log_mul (exp_pos _).ne' s.pos.ne',log_exp]
  nlinarith only [range_lower hk hr,range_upper hk hr hm, Nat.cast_nonneg (α := ℝ) s.H,
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) s.H)]

lemma Admissible.copies_bounds (ha : s.Admissible A B) (hp : 0 < A.card) :
    1 ≤ copies A.card B.card ∧ B.card ≤ copies A.card B.card*A.card ∧
      copies A.card B.card*A.card ≤ 2*B.card ∧ copies A.card B.card ≤ 2^17*s.H := by
  have hA : 0 < (A.card:ℝ) := by positivity
  have hB := hp.trans_le ha.order
  have hba : (A.card:ℝ) ≤ B.card := by exact_mod_cast ha.order
  have hl := (div_le_iff₀ hA).mp (Nat.le_ceil ((B.card:ℝ)/A.card))
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (B.card:ℝ)/A.card by positivity)
  have ht := (lt_div_iff₀ hA).mp (show (copies A.card B.card:ℝ)-1 < (B.card:ℝ)/A.card by
    unfold copies; linarith)
  refine ⟨Nat.one_le_of_lt (by unfold copies; positivity),?_,?_,?_⟩
  · unfold copies; exact_mod_cast hl
  · exact_mod_cast (show (copies A.card B.card:ℝ)*A.card ≤ 2*B.card by linarith)
  · unfold copies
    rw [Nat.ceil_le,div_le_iff₀ hA]
    exact_mod_cast ha.ratio

lemma Admissible.bin_large (ha : s.Admissible A B) (hk : 1 ≤ K) (hr : InRange K s)
    (hm : tower K < (m:ℝ)) : 2*s.h*B.card ≤ binExp m (copies A.card B.card) s.h := by
  let z := -log s.p
  let t := copies A.card B.card
  have hH : (1:ℝ) ≤ s.H := by rw [hr.1]; exact_mod_cast cap_pos hk
  have hz : 1024 * (s.H:ℝ) ≤ z := range_lower hk hr
  have hz' : 1024 ≤ z := by linarith
  have hp : 0 < A.card := by exact_mod_cast (exp_pos _).trans_le (ha.large hk hr hm)
  obtain ⟨ht,_,_,hu⟩ := ha.copies_bounds hp
  have htr : (t:ℝ) ≤ 2^18*z := by
    have h : (t:ℝ) ≤ 2^17*s.H := by exact_mod_cast hu
    linarith
  have e : 128 * t * (s.h:ℝ)^2 ≤ exp z := by
    calc
      _ ≤ 128 * (2^18*z) * (2^14*z)^2 := by gcongr; exact h_upper hk hr
      _ = 2^53*z^3 := by ring
      _ ≤ _ := exp_cubic hz'
  have hc : 128 * t * (s.h:ℝ)^2 * s.p ≤ 1 := by
    unfold z at e
    rw [exp_neg,exp_log s.pos,← one_div,le_div_iff₀ s.pos] at e
    exact e
  have H := s.h_pos
  unfold binExp
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hl := mul_le_mul_of_nonneg_right ha.upper
    (show 0 ≤ 32 * (t:ℝ) * (s.h:ℝ)^2 by positivity)
  exact_mod_cast (show 2*(s.h:ℝ)*B.card*(16*t*s.h) ≤ m by
    nlinarith only [hl, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m])

#print axioms Admissible.bin_large
end Scale
end GrowingBudget
