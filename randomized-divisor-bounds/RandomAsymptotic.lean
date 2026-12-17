module
public import RandomDeadline
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open Real Finset Filter GrowingBudget
open scoped Topology

/-- All logarithms in the reported bound are binary. The denominator is
`(log₂ L)^(3/2)`, written using the real square root. -/
def timeBound (n S : ℝ) :=
  let L := logb 2 (n/S)
  n * √L / (logb 2 L * √(logb 2 L))

lemma choose_ratio {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, 4 ≤ L ∧ 1 ≤ logb 2 L ∧
      ∃ k : ℕ, 8 ≤ k ∧ 10^11 < c*k ∧ 1000*(order k:ℝ) ≤ L/4 ∧
        log k ≤ logb 2 L ∧ √(L / logb 2 L) ≤ 2*10^6*k := by
  let M := 10^6 * (10 + 10^11 / c)
  have hm : 0 < M := by unfold M; positivity
  have hlo := Real.isLittleO_log_id_atTop.bound (show 0 < log 2 / M^2 by positivity)
  filter_upwards [hlo,eventually_ge_atTop 4] with L h hl
  have hp : 0 < L := by linarith
  have ht : 1 ≤ logb 2 L := by
    rw [logb,le_div_iff₀ (by positivity),one_mul]
    exact log_le_log (by norm_num) (by linarith)
  have hh : log L ≤ logb 2 L := by
    rw [logb,le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (log_nonneg (by linarith)) log_two_le
  have hz : 0 < logb 2 L := by linarith
  have le : M^2 ≤ L / logb 2 L := by
    change ‖log L‖ ≤ log 2 / M^2 * ‖L‖ at h
    rw [norm_of_nonneg hp.le] at h
    rw [le_div_iff₀ hz,logb,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he := (le_abs_self _).trans h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    linarith
  let r := √(L / logb 2 L)
  have hr : M ≤ r := (le_sqrt (by positivity) (by positivity)).mpr le
  let k := ⌊r/10^6⌋₊
  have hk : (k:ℝ) ≤ r/10^6 := Nat.floor_le (by unfold r; positivity)
  have hk' : r/10^6 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h8 : 10 + 10^11 / c ≤ r/10^6 := by unfold M at hr; linarith
  have h9 : 8 ≤ k := by exact_mod_cast (show (8:ℝ) ≤ k by linarith [show (0:ℝ) ≤ 10^11/c by positivity])
  have low : 10^11 < c*k := by rw [mul_comm,← div_lt_iff₀ hc]; linarith
  have hkl : (k:ℝ) ≤ L := by
    have hrl : r^2 ≤ L := by
      unfold r; rw [sq_sqrt (by positivity)]
      exact div_le_self hp.le ht
    nlinarith
  have lg : log k ≤ logb 2 L := (log_le_log (by positivity) hkl).trans hh
  refine ⟨hl,ht,k,h9,low,?_,lg,by change r ≤ _; linarith [show (8:ℝ) ≤ k by exact_mod_cast h9]⟩
  have hkr : (10^6*(k:ℝ))^2 ≤ L/logb 2 L := by
    rw [← sq_sqrt (div_nonneg hp.le hz.le)]
    apply pow_le_pow_left₀ (by positivity)
    change _ ≤ r
    linarith
  rw [le_div_iff₀ hz] at hkr
  linarith only [hkr,hl,(order_bounds h9).2.2.2,mul_le_mul_of_nonneg_left lg (sq_nonneg (k:ℝ))]

variable {m W T : ℕ} {C : Type} [Fintype C]

/-- Uniform threshold version: the same constant and large-ratio threshold
work for every program and every marked promise. `n` can be `m` or `m+1`. -/
theorem uniform_bound {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, ∀ (m : ℕ) (n S : ℝ), 0 < m → (m:ℝ) ≤ n → n ≤ 2*m → 1 ≤ S →
      L₀ ≤ logb 2 (n/S) → ∀ {W T : ℕ} {C : Type} [Fintype C] (P : RandomBP m W C)
      (Y : Finset (Input m)), (W:ℝ) ≤ (2:ℝ)^S → c/m ≤ density Y → Disjoint Y (forbidden m) →
      P.Separates T Y (forbidden m) (1/3) → timeBound n S / 10^10 ≤ T := by
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 (choose_ratio hc)
  refine ⟨L₀,?_⟩
  intro m n S hm hn hn' hs hl W T C _ P Y hw hy hd he
  let L := logb 2 (n/S)
  obtain ⟨h4,ht,k,hk,low,horder,lg,hk'⟩ := h₀ L hl
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 < S := by linarith
  have hn0 : 0 < n := by linarith
  have hlm : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S) := by
    have e : L*log 2 ≤ log 2 + log ((m:ℝ)/S) := by
      rw [← log_mul (by norm_num) (by positivity)]
      unfold L logb
      rw [div_mul_cancel₀ _ (by positivity),← mul_div_assoc]
      exact log_le_log (by positivity) (div_le_div_of_nonneg_right hn' hs0.le)
    nlinarith only [e,h4,horder,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ L by linarith)]
  have hwp : 0 < W := by
    by_contra! hh
    have : (∑ c, P.law c) = 0 := sum_eq_zero fun c _ => by have := (P.code c).start.isLt; omega
    linarith [P.total]
  have hlarge : 10^11 < density Y*m*k := low.trans_le
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hy) (Nat.cast_nonneg _))
  have t := finite_deadline P he hd hk hs hm hwp hw hlm hlarge
  have hz : 0 < logb 2 L := by linarith
  change n * √L / (logb 2 L * √(logb 2 L)) / 10^10 ≤ T
  have hsqrt : n * √L / (logb 2 L * √(logb 2 L)) = n * √(L/logb 2 L) / logb 2 L := by
    rw [Real.sqrt_div (by linarith)]
    field_simp
  rw [hsqrt,div_le_iff₀ (by norm_num),div_le_iff₀ hz]
  have hstep := mul_le_mul hn' hk' (sqrt_nonneg _) (by positivity)
  linarith only [hstep,t,mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg (α:=ℝ) T),
    mul_nonneg hz.le (Nat.cast_nonneg (α:=ℝ) T)]

/-- Theorem 1, with `S=o(m)` expressed by the limit of `S/m`.
The implicit Omega constant is absolute, and the threshold can depend on c. -/
theorem randomized_lower_bound {c : ℝ} (hc : 0 < c) (S : ℕ → ℝ)
    (hs : ∀ᶠ m : ℕ in atTop, 1 ≤ S m)
    (ho : Tendsto (fun m : ℕ => S m / (m:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} {C : Type} [Fintype C] (P : RandomBP m W C)
      (Y : Finset (Input m)), (W:ℝ) ≤ (2:ℝ)^(S m) → c/m ≤ density Y → Disjoint Y (forbidden m) →
      P.Separates T Y (forbidden m) (1/3) → timeBound m (S m) / 10^10 ≤ T := by
  obtain ⟨L₀,h⟩ := uniform_bound hc
  have hx : Tendsto (fun m : ℕ => (m:ℝ)/S m) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    let B := max b 1
    have hp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hs,eventually_gt_atTop 0,ho.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/B by positivity))] with m hS hm hb
    change S m / (m:ℝ) < 1/B at hb
    apply (le_max_left b 1).trans
    rw [le_div_iff₀ (by linarith : 0 < S m)]
    rw [div_lt_div_iff₀ (by positivity) hp] at hb
    unfold B at *
    linarith
  have he := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hx
  filter_upwards [hs,eventually_gt_atTop 0,he.eventually (eventually_ge_atTop L₀)] with m hS hm hL
  exact h m m (S m) hm le_rfl (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hS hL

#print axioms uniform_bound
#print axioms randomized_lower_bound
end RandomizedDivisorBounds
