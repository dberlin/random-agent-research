module
public import KilledKernel
public import WindowTail

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Filter Real Finset
open scoped Topology Classical

def stripTime (n : ℕ) := ⌈logLength n ^ 6⌉₊
def bridgeTime (n : ℕ) := (windowTime n).val - stripTime n
def restTime (n : ℕ) := n - (windowTime n).val

lemma restTime_tendsto : Tendsto restTime atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [windowTime_eventually, eventually_ge_atTop (2*i)] with n hw hn
  unfold restTime
  omega

lemma bridge_scales : ∀ᶠ n in atTop,
    bridgeTime n + stripTime n = (windowTime n).val ∧
    logLength n ^ 4 ≤ 2 * √(bridgeTime n:ℝ) ∧
    √(stripTime n:ℝ) ≤ 2 * logLength n ^ 3 ∧
    √(n:ℝ) ≤ 2 * √(restTime n:ℝ) := by
  filter_upwards [windowTime_eventually,logLength_tendsto.eventually_ge_atTop 2] with n hw hl
  let l := logLength n
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl2 : 2 ≤ l := hl
  have hl0 := zero_lt_one.trans_le hl1
  have h6 := one_le_pow₀ (n := 6) hl1
  have ht : (stripTime n:ℝ) ≤ 2*l^6 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ l^6)).le.trans
    (by linarith only [h6])
  have hk : l^8 ≤ ((windowTime n).val:ℝ) := by rw [hw.1]; exact Nat.le_ceil _
  have ht' : 2 * (stripTime n:ℝ) ≤ l^8 := by
    rw [show l^8 = l^2 * l^6 by ring]
    exact (show 2 * (stripTime n:ℝ) ≤ 4 * l^6 by linarith only [ht]).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hl2]) (by positivity))
  have htk : stripTime n ≤ (windowTime n).val := by
    exact_mod_cast (show (stripTime n:ℝ) ≤ ((windowTime n).val:ℝ) by
      linarith only [ht',hk,Nat.cast_nonneg (α := ℝ) (stripTime n)])
  refine ⟨Nat.sub_add_cancel htk,?_,?_,?_⟩
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply le_sqrt_of_sq_le
    rw [bridgeTime, Nat.cast_sub htk]
    change (l^4/2)^2 ≤ _
    linarith only [hk,ht',show 0 ≤ l^8 by positivity]
  · change √(stripTime n:ℝ) ≤ 2 * l^3
    rw [sqrt_le_left (by positivity)]
    linarith only [ht,h6]
  · have hnb : n ≤ 4 * restTime n := by unfold restTime; omega
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast hnb

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

theorem strip_remainder : ∀ᶠ n in atTop, ∀ h : ℝ,
    p.stripProb (stripTime n) (logLength n ^ 2) h ≤ 2 / (n+1:ℝ) := by
  obtain ⟨c,hc,hstrip⟩ := p.stripProb_le_exp
  filter_upwards [logLength_tendsto.eventually_ge_atTop 1,
    logLength_tendsto.eventually_ge_atTop (2/c)] with n hl hcl
  intro h
  let l := logLength n
  have hl1 : 1 ≤ l := hl
  have hl0 := zero_lt_one.trans_le hl1
  have hrate : l ≤ c * (stripTime n:ℝ) / (1 + (l^2)^2) := by
    rw [le_div_iff₀ (by positivity)]
    calc l * (1+(l^2)^2) ≤ l * (2*l^4) := by
           apply mul_le_mul_of_nonneg_left _ hl0.le
           linarith only [one_le_pow₀ (n := 4) hl1]
         _ = 2*l^5 := by ring
         _ ≤ l*c*l^5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hcl) (by positivity)
         _ = c*l^6 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le
  apply (hstrip (stripTime n) (logLength n ^ 2) h (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hrate)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [exp_neg, show l = log ((n:ℝ)+1) by rfl, exp_log (by positivity), div_eq_mul_inv]

/-- The fluctuation of the last `T` steps costs only a logarithm after the
survival probability up to the bridge is included. -/
lemma bridge_cost {M C B l R m t x v : ℝ} (hM : 0 < M) (hC : 0 < C) (hB : 0 < B)
    (hl : 1 ≤ l) (hr : R ≤ l) (hm : l^4 ≤ 2*m) (ht : t ≤ 2*l^3)
    (hx : x ≤ 2*l^2) (hv : 0 ≤ v) (hu : v*m ≤ B*(1+x)) :
    C * (R + 4*l + M*t) * v ≤ C * (5+2*M) * (6*B) * l := by
  have hl0 := zero_lt_one.trans_le hl
  have hv' : l^2 * v ≤ 6*B := by
    apply le_of_mul_le_mul_left _ (show 0 < l^2 by positivity)
    calc l^2 * (l^2*v) = l^4*v := by ring
         _ ≤ 2*m*v := mul_le_mul_of_nonneg_right hm hv
         _ ≤ 2*B*(1+x) := by linarith only [hu]
         _ ≤ 2*B*(3*l^2) := mul_le_mul_of_nonneg_left
           (by linarith only [hx, one_le_pow₀ (n := 2) hl]) (by positivity)
         _ = l^2*(6*B) := by ring
  calc C * (R + 4*l + M*t) * v ≤ C * ((5+2*M)*l^3) * v := by
         apply mul_le_mul_of_nonneg_right _ hv
         apply mul_le_mul_of_nonneg_left _ hC.le
         have h3 : l ≤ l^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
         linarith only [hr,h3,mul_le_mul_of_nonneg_left ht hM.le]
       _ = C * (5+2*M) * (l^2*v) * l := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by positivity)) hl0.le

end Walk
end
end CriticalOverlap
