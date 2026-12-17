module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real GrowingBudget AdaptiveDivisorBounds SieveModel

variable {m A k r : ℕ}

/-- The two weights, the light factor and the marked prime together cost
at most twelve copies of the depth in the short expansion. -/
theorem error_rounding (hl : 10^20 ≤ log m) (hr : r ≤ m/100) :
    2*((2:ℝ)^r)^12 ≤ 2^m * (1/(m:ℝ)^10) := by
  have hm : 0 < m := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hl
  have hlog : log m ≤ (m:ℝ)/256 + 8 := by
    have h := log_le_sub_one_of_pos (show 0 < (m:ℝ)/2^8 by positivity)
    rw [log_div (by positivity) (by positivity),log_pow] at h
    push_cast at h
    linarith only [h,log_two_le]
  have hr' : 100 * (r:ℝ) ≤ m := by exact_mod_cast (show 100*r ≤ m by omega)
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  push_cast
  linarith only [hlog,hl,hr',log_two_le,
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) r)]

/-- The low range is smaller than the depth by a factor of at least
`(A*k)^2`; this pays for the loss in passing from `d` to `m+3`. -/
theorem error_scale {γ : ℝ} (hg : 0 < γ) (ha : 100 ≤ A) (hk : 8 ≤ k)
    (hγ : 10^12 ≤ γ * A) (hl : 0 < low A m k) (hr : depth A m k ≤ m/100)
    (hp : (moments A k:ℝ) ≤ 20000*A*k^2*log k)
    (hs : m+3 ≤ 1024*A*moments A k*bits A m k) :
    let d := bits A m k
    let l := low A m k
    let r := depth A m k
    2 ≤ d ∧ l < d ∧ 32*d ≤ r ∧
    (8*(4*((l:ℝ)/r)^2 + 1/(m:ℝ)^10) + 1/(m:ℝ)^10) * (m+3) * 68 ≤ γ*d := by
  let d := bits A m k
  let l := low A m k
  let r := depth A m k
  have ha' : 0 < A := by omega
  have hk' : 0 < k := by omega
  have hprod : l * (A*k^2) ≤ d := Nat.div_mul_le_self _ _
  have hak : 2 ≤ A*k^2 := by
    exact le_trans (by omega : 2 ≤ A) (Nat.le_mul_of_pos_right A (by positivity))
  have hd : A*k^2 ≤ d := (Nat.le_mul_of_pos_left _ hl).trans hprod
  have hl' : l < d := lt_of_lt_of_le (by
    have := Nat.mul_le_mul_left l hak
    change 0 < l at hl
    omega) hprod
  have hdr : 32*d ≤ r := Nat.mul_le_mul_right d (by omega : 32 ≤ A)
  have hdm : d ≤ m := by change r ≤ m/100 at hr; omega
  have hd' : 0 < d := by omega
  have hm : 0 < m := by omega
  have h1 : 1 ≤ (A:ℝ)*k := by exact_mod_cast (show 1 ≤ A*k from Nat.mul_pos ha' hk')
  have h2 : (A:ℝ)*k ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_left A (show k ≤ k^2 by nlinarith)).trans (hd.trans hdm)
  refine ⟨hak.trans hd,hl',hdr,?_⟩
  have hlow : (l:ℝ)/r ≤ 1 / ((A:ℝ)*k)^2 := by
    have H : (l:ℝ) * (A*k^2) ≤ d := by exact_mod_cast hprod
    change (l:ℝ)/(↑(A*d):ℝ) ≤ _
    rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) A)]
  have ht : 1/(m:ℝ)^10 ≤ 1/((A:ℝ)*k)^4 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h2 4).trans
      (pow_le_pow_right₀ (h1.trans h2) (by decide))
  have he : 8*(4*((l:ℝ)/r)^2 + 1/(m:ℝ)^10) + 1/(m:ℝ)^10 ≤ 41/((A:ℝ)*k)^4 := by
    have sq := pow_le_pow_left₀ (by positivity) hlow 2
    conv_rhs at sq => rw [div_pow,one_pow,← pow_mul,show 2*2=4 by decide]
    rw [div_eq_mul_one_div 41]
    linarith only [sq,ht]
  have hn : (m:ℝ)+3 ≤ 20480000 * A^2 * k^3 * d := by
    have hm' : (m:ℝ)+3 ≤ 1024*A*moments A k*d := by exact_mod_cast hs
    have hlog : log k ≤ k := by linarith [log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ))]
    have p := hp.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    linarith only [hm',mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 1024*A*d)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul he hn (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 68)).trans
  have hbig := hγ.trans (le_mul_of_one_le_right (by positivity) h1)
  change _ ≤ γ * d
  field_simp
  linarith only [hbig]

#print axioms error_rounding
#print axioms error_scale
end LeastPrimeBitBounds.Narrow
