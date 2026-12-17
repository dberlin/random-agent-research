import FiniteBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth estimates for the actual floor of n^α and inversion of the
finite degree bound. Logarithms without a subscript are natural. -/
namespace ModularFactorBounds
open Real Filter Asymptotics
noncomputable section

variable {α β : ℝ} {n p S d H : ℕ}

def width (α : ℝ) (n : ℕ) := ⌊(n:ℝ)^α⌋₊
def radius (α : ℝ) (n : ℕ) := √((n:ℝ)/width α n)
def logBits (x : ℝ) := Real.log x / Real.log 2
def budget (δ : ℕ → ℝ) (n : ℕ) := logBits ((n:ℝ)^4 / δ n)
def scalePower (d : ℕ) (x : ℝ) := x ^ ((↑(d-1):ℝ)⁻¹)

theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem power_grows (hα : 0 < α) : Tendsto (fun n : ℕ => (n:ℝ)^α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

theorem log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_smaller (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤ (n:ℝ)^α := by
  have h := ((isLittleO_log_rpow_atTop hα).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (inv_pos.mpr hc)
  filter_upwards [h] with n hn
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) α)] at hn
  rw [← div_eq_inv_mul,le_div_iff₀ hc] at hn
  exact (mul_comm c _).le.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hc.le).trans hn)

private theorem large_factor (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ width α n ∧ 128*n^2 ≤ 2^(width α n-1) := by
  have h2 := log_two
  filter_upwards [(power_grows hα).eventually_ge_atTop 4, log_smaller hα
    (show 0 < 16/log 2 by positivity), (log_grows.eventually_ge_atTop (log 2)),
    eventually_ge_atTop 1] with n hn hlog hmin hpos
  have hk : 3 ≤ width α n := Nat.le_floor (by norm_num; linarith)
  refine ⟨hk,?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hpos
  have hfloor : (n:ℝ)^α < (width α n:ℝ) + 1 := Nat.lt_floor_add_one _
  have low : 16*log n ≤ (n:ℝ)^α * log 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2] at hlog; exact hlog
  have log128 : log 128 = 7*log 2 := by
    rw [show (128:ℝ) = 2^(7:ℕ) by norm_num,log_pow]; norm_num
  have goal : 128*(n:ℝ)^2 ≤ 2^(width α n-1) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log128, log_pow, log_pow, Nat.cast_sub (show 1 ≤ width α n by omega)]
    push_cast
    nlinarith only [low,hmin,h2,mul_lt_mul_of_pos_right hfloor h2]
  exact_mod_cast goal

private theorem small_factor (hα : α < 1) : ∀ᶠ n : ℕ in atTop, 4*width α n ≤ n := by
  filter_upwards [(power_grows (sub_pos.mpr hα)).eventually_ge_atTop 4, eventually_ge_atTop 1]
    with n hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have he : (n:ℝ)^(1-α)*(n:ℝ)^α = n := by rw [← rpow_add hn', sub_add_cancel, rpow_one]
  have h : (4:ℝ)*width α n ≤ n := calc
    _ ≤ (n:ℝ)^(1-α)*(n:ℝ)^α := mul_le_mul hn (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = _ := he
  exact_mod_cast h

theorem growth_conditions (hα : 0 < α) (hα' : α < 1) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ width α n ∧ 4*width α n ≤ n ∧
      128*n^2 ≤ 2^(width α n-1) ∧ 1048576*2^H ≤ n := by
  filter_upwards [large_factor hα, small_factor hα', eventually_ge_atTop (1048576*2^H)]
    with n ha hb hc using ⟨ha.1,hb,ha.2,hc⟩

theorem radius_lower (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^((1-α)/2) ≤ radius α n := by
  filter_upwards [large_factor hα, eventually_ge_atTop 1] with n ha hp
  have hn : (0:ℝ) < n := by exact_mod_cast hp
  have hk : (0:ℝ) < width α n := by exact_mod_cast (show 0 < width α n by omega)
  rw [show (1-α)/2 = (1-α)*(1/2) by ring, rpow_mul hn.le, ← sqrt_eq_rpow,
    rpow_sub hn, rpow_one]
  exact sqrt_le_sqrt (div_le_div_of_nonneg_left hn.le hk (Nat.floor_le (by positivity)))

theorem power_below_width (hα : 0 < α) (hβ : β < α) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^β ≤ width α n := by
  filter_upwards [(power_grows (sub_pos.mpr hβ)).eventually_ge_atTop (2*K),
    eventually_ge_atTop 1] with n hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have h := mul_le_mul_of_nonneg_right hn (rpow_nonneg hn'.le β)
  rw [← rpow_add hn', sub_add_cancel] at h
  have hfloor : (n:ℝ)^α < (width α n:ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hk : 1 ≤ width α n
  · have : (1:ℝ) ≤ width α n := by exact_mod_cast hk
    linarith
  · have ha : (1:ℝ) ≤ (n:ℝ)^α := Real.one_le_rpow (by exact_mod_cast hp) (by linarith)
    have := Nat.le_floor (n := 1) (by simpa using ha)
    contradiction

private theorem degree_log (p d H : ℕ) (hd : 2 ≤ d) : ∃ K : ℝ, 0 < K ∧
    ∀ S, (degreeBound p S d H : ℝ) ≤ K * (log (S+2:ℝ))^(d-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let A := ((H:ℝ)+1 + 3*j)/log 2
  have h2 := log_two
  have hA : 0 < A := by unfold A; positivity
  refine ⟨((p:ℝ)+1)*(H+1)*(((p:ℝ)+1)*A)^j,by positivity,?_⟩
  intro S
  have hlog : log 2 ≤ log (S+2:ℝ) := log_le_log (by norm_num) (by linarith)
  have hp : 0 ≤ log (S+2:ℝ) := (h2.trans_le hlog).le
  have hN := Nat.pow_log_le_self 2 (show S+2 ≠ 0 by omega)
  have hnat := log_le_log (show (0:ℝ) < 2^(Nat.log 2 (S+2)) by positivity)
    (show (2:ℝ)^(Nat.log 2 (S+2)) ≤ S+2 by exact_mod_cast hN)
  rw [log_pow] at hnat
  have hprec : (prec S:ℝ)*log 2 ≤ 3*log (S+2:ℝ) := by
    unfold prec; push_cast; linarith
  have he : ((H:ℝ)+1+j*prec S) ≤ A * log (S+2:ℝ) := by
    unfold A; rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    nlinarith only [mul_le_mul_of_nonneg_left hprec (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ H+1)]
  rw [degreeBound,Nat.succ_sub_one]; push_cast
  rw [mul_assoc (((p:ℝ)+1)*(H+1)), ← mul_pow, mul_assoc ((p:ℝ)+1) A]
  gcongr <;> linarith

/-- Invert V ≤ K (log(S+2))^(d-1), dropping the additive constant even
for circuits initially allowed to have no gates. -/
private theorem invert_log {V : ℕ → ℝ} (hV : Tendsto V atTop atTop) {K : ℝ} (hK : 0 < K)
    (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ S : ℕ,
      V n ≤ K*(log (S+2:ℝ))^(d-1) → exp (c * scalePower d (V n)) ≤ S := by
  let j := d-1
  have hj : j ≠ 0 := by unfold j; omega
  let D := K^(↑j:ℝ)⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1/(2*D),by positivity,?_⟩
  filter_upwards [hV.eventually_gt_atTop (K*(log 4)^j),hV.eventually_ge_atTop 0] with n hn hn'
  intro S hs
  have hS : 2 ≤ S := by
    by_contra! hh
    have h1 : log (S+2:ℝ) ≤ log 4 := log_le_log (by positivity) (by exact_mod_cast (show S+2 ≤ 4 by omega))
    have h0 : 0 ≤ log (S+2:ℝ) := log_nonneg (by linarith)
    exact hn.not_ge (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) hK.le))
  have hS' : (2:ℝ) ≤ S := by exact_mod_cast hS
  have hlog : log (S+2:ℝ) ≤ 2*log S := by
    have h := log_le_log (show (0:ℝ)<S+2 by positivity) (show (S+2:ℝ) ≤ S*S by nlinarith)
    rw [log_mul (by linarith) (by linarith)] at h; linarith
  have h0 : 0 ≤ log S := log_nonneg (by linarith)
  have hbound : scalePower d (V n) ≤ 2*D*log S := by
    apply le_of_pow_le_pow_left₀ hj (by positivity)
    change (V n ^ (↑j:ℝ)⁻¹)^j ≤ _
    rw [Real.rpow_inv_natCast_pow hn' hj, mul_comm 2 D, mul_assoc, mul_pow,
      show D^j = K from Real.rpow_inv_natCast_pow hK.le hj]
    exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by linarith)) hlog _) hK.le)
  rw [← exp_log (by linarith : (0:ℝ) < S), exp_le_exp, one_div, ← div_eq_inv_mul,
    div_le_iff₀ (by positivity), mul_comm]
  exact hbound

/-- A reusable transfer of the finite result at any desired divergent scale. -/
theorem scale_transfer [Fact p.Prime] (hd : 2 ≤ d) (hα : 0 < α) (hα' : α < 1)
    {l w : ℕ → ℕ} {V δ : ℕ → ℝ} (hV : Tendsto V atTop atTop) {K θ ρ : ℝ} (hK : 0 < K)
    (hθ : 0 < θ) (hθ' : θ < 1/2) (hρ : ρ < θ)
    (hparam : ∀ᶠ n : ℕ in atTop, 0 < δ n ∧ 0 < l n ∧ l n ≤ w n ∧
      log ((n:ℝ)^4/δ n) ≤ l n * entropyGap θ ∧ V n*l n ≤ K*radius α n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, ∀ z : Positions (w n) (width α n),
      ∀ out : Bool × Fin (w n) → Signal, Circuit p n S d out → Recovers n z ρ (δ n) out →
      exp (c * scalePower d (V n)) ≤ S := by
  obtain ⟨H,hH⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (θ-ρ)/2 by linarith)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hH
  have gap : ρ + 2/(2:ℝ)^H ≤ θ := by rw [div_eq_mul_inv]; linarith
  obtain ⟨B,hB,hdegree⟩ := degree_log p d H hd
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨c,hc,hc'⟩ := invert_log hV (show 0 < K*96*p*B by positivity) hd
  refine ⟨c,hc,?_⟩
  filter_upwards [hc',hparam,growth_conditions hα hα' H] with n hinv hpar hg
  obtain ⟨hδ,hl,hw,hent,hscale⟩ := hpar
  obtain ⟨hk,hn,hbig,hlarge⟩ := hg
  intro S z out hcir hsucc
  apply hinv
  have hf : radius α n ≤ 96*p*l n*(degreeBound p S d H:ℝ) :=
    recovery_finite hk hn hbig hlarge hδ hθ hθ' gap hl hw hent hcir hsucc
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < l n by exact_mod_cast hl)
  nlinarith only [hscale, mul_le_mul_of_nonneg_left hf hK.le,
    mul_le_mul_of_nonneg_left (hdegree S) (by positivity : (0:ℝ) ≤ K*96*p*l n)]

end
end ModularFactorBounds
