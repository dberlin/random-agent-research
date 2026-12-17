import EntropyData

noncomputable section
namespace GrowingBudget.Restrict
open Finset Real RestrictionEnvelope
open scoped Classical
variable {K : ℝ} {m : ℕ} {s : Scale} {n : ℝ}

def k (K : ℝ) : ℝ := ⌈K+1⌉₊
def base (K n : ℝ) := k K*n/segments K

lemma k_lo (hk : 1 ≤ K) : 1 ≤ k K := (by linarith : 1 ≤ K+1).trans (Nat.le_ceil _)
lemma k_pos (hk : 1 ≤ K) : 0 < k K := lt_of_lt_of_le zero_lt_one (k_lo hk)
lemma seg_pos (K : ℝ) : 0 < (segments K:ℝ) := by unfold segments; positivity
lemma rate_pos (K : ℝ) : 0 < smallRate K := by unfold smallRate; positivity

lemma cap_large (hk : 1 ≤ K) : 2 ≤ cap K ∧ depth K ≤ cap K := by
  have hp : 0 < K+1 := by linarith
  have hd : 1 ≤ D K := by unfold D; exact Nat.one_le_of_lt (by positivity)
  have h : depth K + 1 ≤ (depth K + 1)^2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold cap
  have l := Nat.le_mul_of_pos_left ((depth K + 1)^2) (show 0 < 128*D K by omega)
  have r := Nat.le_mul_of_pos_right (128*D K) (show 0 < (depth K + 1)^2 by positivity)
  omega

lemma seg_le (hk : 1 ≤ K) : (segments K:ℝ) ≤ 2^cap K := by
  unfold segments; push_cast
  exact pow_le_pow_right₀ (by norm_num) (cap_large hk).2

lemma rate_le (hk : 1 ≤ K) : smallRate K ≤ 1/4 := by
  have hh := (cap_large hk).1
  exact one_div_le_one_div_of_le (by norm_num) (by
    exact (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

lemma rate_times (hk : 1 ≤ K) (n : ℝ) (hn : 0 ≤ n) : smallRate K * n ≤ base K n := by
  have hs := seg_pos K
  have hr : (segments K:ℝ) ≤ 2^(8*cap K) :=
    (seg_le hk).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold smallRate base
  rw [div_mul_eq_mul_div,one_mul]
  exact (div_le_div_of_nonneg_left hn hs hr).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hn (k_lo hk)) hs.le)

lemma n_large (hk : 1 ≤ K) (size : (2:ℝ)^(32*cap K) ≤ n) :
    2*(segments K:ℝ) ≤ n := by
  have hh := (cap_large hk).1
  apply (mul_le_mul_of_nonneg_left (seg_le hk) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans size

lemma base_large (hk : 1 ≤ K) (size : (2:ℝ)^(32*cap K) ≤ n) : 2 ≤ base K n := by
  have hn := lt_of_lt_of_le (by positivity) size
  rw [base,le_div_iff₀ (seg_pos K)]
  exact (n_large hk size).trans (le_mul_of_one_le_left hn.le (k_lo hk))

lemma width_estimate (hk : 1 ≤ K) (size : (2:ℝ)^(32*cap K) ≤ s.p*m) :
    s.p * (width K m:ℝ) ≤ 2*base K (s.p*m) := by
  have he : K ≤ k K := (by linarith : K ≤ K+1).trans (Nat.le_ceil _)
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hk' : 0 < K := by linarith
  have e : (width K m:ℝ) ≤ K*m/segments K+1 := (Nat.ceil_lt_add_one (by positivity)).le
  apply (mul_le_mul_of_nonneg_left e s.pos.le).trans
  have h : s.p * (K * m / segments K) ≤ base K (s.p*m) := by
    rw [← mul_div_assoc,show s.p*(K*m) = K*(s.p*m) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (mul_nonneg s.pos.le hm))
      (seg_pos _).le
  rw [mul_add,mul_one]; linarith only [h,s.le_one,base_large hk size]

lemma total_cost_lt (hk : 1 ≤ K) (size : (2:ℝ)^(32*cap K) ≤ n) :
    1 + 2*(n/2^(16*cap K)) + (4/2^(11*cap K))*n +
        n*(1/2^(16*cap K) + segments K*(1/base K n)) < smallRate K*n/2 := by
  have hh := (cap_large hk).1
  have hn : 0 < n := lt_of_lt_of_le (by positivity) size
  have hs := seg_pos K
  have hp := k_pos hk
  have one : (1:ℝ) + (segments K:ℝ)^2 ≤ n/2^(16*cap K) := by
    rw [le_div_iff₀ (by positivity)]
    have hu : (1:ℝ) + (segments K:ℝ)^2 ≤ 2^(2*cap K+1) := by
      rw [pow_succ (2:ℝ) (2*cap K),mul_comm 2 (cap K),pow_mul]
      have h := pow_le_pow_left₀ hs.le (seg_le hk) 2
      have ho : (1:ℝ) ≤ (2^cap K:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      linarith only [h,ho]
    apply (mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^(16*cap K) by positivity)).trans
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans size
  have widthBound : n * (segments K*(1/base K n)) ≤ (segments K:ℝ)^2 := by
    unfold base
    field_simp
    exact k_lo hk
  have cost (j : ℕ) (hj : 8*cap K + 6 ≤ j) : 64*(n/2^j) ≤ smallRate K*n := by
    unfold smallRate
    rw [← mul_div_assoc,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : (2:ℝ)^(8*cap K)*64 ≤ 2^j := by
      rw [show (64:ℝ) = 2^6 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hj
    linarith only [mul_le_mul_of_nonneg_left hu hn.le]
  rw [mul_add n,mul_one_div,div_mul_eq_mul_div, mul_div_assoc]
  have hsmall : 0 < smallRate K*n := mul_pos (rate_pos _) hn
  linarith only [one,widthBound,cost (11*cap K) (by omega),cost (16*cap K) (by omega),hsmall]

#print axioms total_cost_lt
end GrowingBudget.Restrict
