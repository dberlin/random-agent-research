module
public import BitDeadline

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Filter Real GrowingBudget AdaptiveDivisorBounds
open scoped Topology

lemma invert {L k : ℝ} (hL : 10^18 ≤ L) (hk : 8 ≤ k)
    (hl : L/2 ≤ 1 + 10^9*k^2*log k) :
    8 < k ∧ √(L / logb 2 L) ≤ 10^5*k := by
  have kp : 0 < k := by linarith
  have lp : 0 < log 2 := by positivity
  have ll : 1 ≤ logb 2 L := by
    rw [logb,le_div_iff₀ lp,one_mul];exact log_le_log (by norm_num) (by linarith)
  have ll' : 0 < logb 2 L := by linarith
  constructor
  · by_contra! h
    have he : k = 8 := by linarith
    rw [he] at hl
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(div_le_iff₀ ll').mpr ?_⟩
  rcases le_total k L with h|h
  · have h1 : log k ≤ logb 2 L := by
      rw [logb,le_div_iff₀ lp]
      exact (mul_le_of_le_one_right (log_nonneg (by linarith)) (by linarith [log_two_le])).trans (log_le_log kp h)
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg k),hl,hL]
  · nlinarith only [h,hk,mul_le_mul_of_nonneg_left ll (sq_nonneg k)]

/-- Conversion at length `n`, including the three fixed bits. -/
theorem uniform_time : ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} {S : ℝ} (P : BP (n-3) w) (a : Bool),
    SolvesAt P T a → 1 ≤ S → (w:ℝ) ≤ 2^S →
    let L := logb 2 (n/S)
    10^18 ≤ L → (n:ℝ) * √(L / logb 2 L) / 400000 ≤ T := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 deadline_log
  filter_upwards [eventually_ge_atTop (M+6)] with n hn w T S P a hs hS hw
  let m := n-3
  let k := budget m T
  have hm : 0 < m := by unfold m;omega
  have hnm : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by unfold m;omega)
  have sp : 0 < S := by linarith
  have np : 0 < n := by omega
  intro L hL
  have hk : 8 ≤ k := le_max_left ..
  have eq := hM m (by unfold m;omega) P a hs hS hw hk (budget_fit hm)
  have hl : L/2 ≤ 1 + 10^9*(k:ℝ)^2*log k := by
    have h : log (n/S) ≤ log (2*(m/S)) := log_le_log (by positivity) (by rw [← mul_div_assoc];gcongr)
    rw [log_mul (by norm_num) (by positivity)] at h
    have e : log (n/S) = L*log 2 := by unfold L logb;rw [div_mul_cancel₀ _ (by positivity)]
    linarith only [e,h,eq,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ L by linarith)]
  obtain ⟨hk',h⟩ := invert (k:=(k:ℝ)) (L:=L) hL (by exact_mod_cast hk) hl
  have hkT : (k:ℝ)*m ≤ 2*T := by
    have h1 : 8 < k := by exact_mod_cast hk'
    have h2 : k = 2+⌈(T:ℝ)/m⌉₊ := max_eq_right (by unfold k budget at h1;omega)
    have h3 : (k:ℝ) ≤ 3+T/(m:ℝ) := by
      rw [h2,Nat.cast_add];push_cast;linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (T:ℝ)/m)]
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at h3
    nlinarith only [h3,mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]
  apply le_trans (b:=(2*(m:ℝ))*(10^5*k)/400000)
  · gcongr
  linarith

/-- The time bound holds for any sublinear space envelope, even when no
assumption is made about the computation after the separating deadline. -/
theorem deterministic_lower_bound (S : ℕ → ℝ) (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ S n)
    (ho : Tendsto (fun n : ℕ => S n / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} (P : BP (n-3) w) (a : Bool),
    Absorbs P → SeparatesBy P T a → (w:ℝ) ≤ 2^(S n) →
    let L := logb 2 (n/S n)
    (n:ℝ) * √(L / logb 2 L) / 400000 ≤ T := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)/S n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    let B := max b 1
    have hp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hs,eventually_gt_atTop 0,ho.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/B by positivity))] with n hS hn hb
    change S n / (n:ℝ) < 1/B at hb
    apply (le_max_left b 1).trans
    rw [le_div_iff₀ (by linarith : 0 < S n)]
    rw [div_lt_div_iff₀ (by positivity) hp] at hb
    unfold B at *;linarith
  have he := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hx
  filter_upwards [uniform_time,hs,he.eventually (eventually_ge_atTop (10^18))] with n h hS hL w T P a hp hsep hw
  exact h P a (hsep.solvesAt hp) hS hw hL

theorem linear_time_exponential_width (C : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} (P : BP (n-3) w) (a : Bool),
      Absorbs P → SeparatesBy P T a → T ≤ C*n → (2:ℝ)^(c*n) ≤ w := by
  let k := 8+2*C
  let B := exp (10^9*(k:ℝ)^2*log k)
  have bp : 0 < B := exp_pos _
  refine ⟨1/(2*B),by positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 deadline_log
  filter_upwards [eventually_ge_atTop (M+6),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*B))] with n hn hl w T P a hp hsep ht
  change 2*B < n at hl
  let m := n-3
  have hmn : n ≤ 2*m := by unfold m;omega
  have hm : 0 < m := by unfold m;omega
  have hT : T+2*m ≤ k*m := by
    have h1 := ht.trans (Nat.mul_le_mul_left C hmn)
    unfold k;nlinarith
  have wp : (0:ℝ)<w := by exact_mod_cast Nat.zero_lt_of_lt P.start.isLt
  let S := max 1 (logb 2 w)
  have hs : 1 ≤ S := le_max_left ..
  have hw : (w:ℝ) ≤ 2^S := by
    have e : logb 2 w ≤ S := le_max_right ..
    exact (rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) wp).symm.le.trans
      (rpow_le_rpow_of_exponent_le (by norm_num) e)
  have e := hM m (by unfold m;omega) P a (hsep.solvesAt hp) hs hw (show 8 ≤ k by unfold k;omega) hT
  have sp : 0 < S := by linarith
  have h : (m:ℝ)/S ≤ B := (log_le_iff_le_exp (by positivity)).mp e
  rw [div_le_iff₀ (by linarith : 0 < S)] at h
  have hc : 1/(2*B)*n ≤ S := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h,show (n:ℝ) ≤ 2*m by exact_mod_cast hmn]
  have h1 : 1 < S := by
    apply lt_of_lt_of_le _ hc
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)];linarith
  have eq : S = logb 2 w := max_eq_right (by unfold S at h1; exact (lt_of_not_ge fun h => h1.not_ge (max_le le_rfl h)).le)
  rw [eq] at hc
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc).trans_eq
    (rpow_logb (by norm_num) (by norm_num) wp)

#print axioms uniform_time
#print axioms deterministic_lower_bound
#print axioms linear_time_exponential_width
end LeastPrimeBitBounds
