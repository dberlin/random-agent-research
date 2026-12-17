module

public import SharedSummaries.AdaptiveMoment
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace SharedSummaries
open Real Filter
namespace AdaptiveSummary

/-- A constant simultaneously controlling the moment base and the
Walsh-discrepancy error. -/
def scale (δ : ℝ) := min (δ^2) (β * log 2 / (2*(log 2 - log (2*δ))+1))

theorem scale_bounds {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) :
    0 < scale δ ∧ scale δ ≤ δ^2 ∧ scale δ ≤ 1 ∧
      scale δ * (2*(log 2 - log (2*δ))+1) ≤ β * log 2 := by
  have hn := log_nonpos (by positivity : 0 ≤ 2*δ) (by linarith)
  have h2 : 0 < log 2 := by positivity
  have ht : 0 < 2*(log 2 - log (2*δ))+1 := by linarith
  have hp := beta_pos
  unfold scale
  exact ⟨by positivity,min_le_left ..,(min_le_left ..).trans (by nlinarith),
    (le_div_iff₀ ht).mp (min_le_right ..)⟩

/-- The one-unit rounding loss contributes at most `e(b+2)` even when
`t` is unbounded. This handles a zero moment without a separate regime. -/
private theorem rounding {b t a : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (ha : 0 < a) (hu : a ≤ 1) :
    let u := a*b/(t+1)
    (u-⌊u⌋₊)*log (t+2) ≤ log (b+2) + 1 := by
  intro u
  have hp : 0 < u := by unfold u; positivity
  have hpos : 0 ≤ u - ⌊u⌋₊ := sub_nonneg.mpr (Nat.floor_le hp.le)
  have hone : u - ⌊u⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hl := log_le_sub_one_of_pos (by positivity : 0 < (t+2)/(b+2))
  rw [log_div (by positivity) (by positivity)] at hl
  have hs : log (t+2) - log (b+2) ≤ (t+1)/b := by
    apply hl.trans
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have he : (u - ⌊u⌋₊)*((t+1)/b) ≤ 1 := by
    apply le_trans _ hu
    calc
      _ ≤ u*((t+1)/b) := by gcongr; simp
      _ = a := by unfold u; field_simp
  have hb' : 0 ≤ log (b+2) := log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hs hpos, he, mul_le_mul_of_nonneg_right hone hb']

private theorem uniform_part {δ b t : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hb : 0 < b) (ht : 0 ≤ t) :
    let u := scale δ*b/(t+1)
    let h := ⌊u⌋₊
    ((h:ℝ)/(2*δ^2*b))^h ≤ exp 1 * (b+2) * exp (-(u*log (t+2))) := by
  intro u h
  obtain ⟨ha,hδ,ha',_⟩ := scale_bounds hd hu
  have hlo : (h:ℝ) ≤ u := Nat.floor_le (by unfold u; positivity)
  have he : (h:ℝ)/(2*δ^2*b) ≤ (t+2)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    apply hlo.trans
    unfold u
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hb.le)
      (by positivity : 0 ≤ t+2)).trans
    nlinarith only [show 0 ≤ δ^2*b*t by positivity]
  have hround := rounding hb ht ha ha'
  apply (pow_le_pow_left₀ (by positivity) he h).trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_inv,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,log_exp]
  change (u-(h:ℝ))*log (t+2) ≤ _ at hround
  linarith

private theorem centered_part {δ b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hb : 0 < b) (t : ℕ) :
    let u := scale δ*b/(t+1)
    let h := ⌊u⌋₊
    (2:ℝ)^(-β*b) * ((2:ℝ)^t/(2*δ))^(2*h) ≤ exp (-(u*log (t+2))) := by
  intro u h
  obtain ⟨ha,_,_,he⟩ := scale_bounds hd hu
  have hm : (h:ℝ) ≤ u := Nat.floor_le (by unfold u; positivity)
  have hn := log_nonpos (by positivity : 0 ≤ 2*δ) (by linarith)
  have h2 : 0 < log 2 := by positivity
  have hcost : (t:ℝ)*log 2 - log (2*δ) ≤ (t+1)*(log 2 - log (2*δ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hmul := mul_le_mul hm hcost (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
    ((Nat.cast_nonneg h).trans hm)
  have hbase := log_le_sub_one_of_pos (show 0 < (t:ℝ)+2 by positivity)
  have hlog := mul_le_mul_of_nonneg_left hbase ((Nat.cast_nonneg h).trans hm)
  have eq : u*((t:ℝ)+1) = scale δ*b := by unfold u; field_simp
  have step := mul_le_mul_of_nonneg_left he hb.le
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_rpow (by norm_num),log_pow,log_div (by positivity) (by positivity),log_pow,log_exp]
  push_cast
  rw [← mul_assoc,eq] at hmul
  nlinarith only [step,hmul,hlog,eq]

private theorem optimize (M : AdaptiveSummary b r t) (hb : 21 ≤ b)
    {δ C : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hc : 0 < C)
    (hw : ∀ (a : Word (2*b)) (g : ℕ → ℝ), (∀ p ∈ primes b, |g p| ≤ 1) →
      |discrepancy b (chi a) g| ≤ C*b*((2:ℝ)^(-β*(b:ℝ)))) :
    success b (fun x p => agrees δ (M.predict x) p) ≤
      (72*(6*exp 1+C))*(b:ℝ)^3 *
        (2:ℝ)^((r:ℝ) - (scale δ/log 2)*b*log ((t:ℝ)+2)/(t+1)) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have bp : 0 < (b:ℝ) := by positivity
  let u := scale δ*b/((t:ℝ)+1)
  let h := ⌊u⌋₊
  let E := exp (-(u*log ((t:ℝ)+2)))
  have hE : 0 < E := exp_pos _
  have hmain : ((h:ℝ)/(2*δ^2*b))^h ≤ exp 1 * (b+2) * E :=
    uniform_part hd hu bp (Nat.cast_nonneg t)
  have herr : (2:ℝ)^(-β*(b:ℝ)) * ((2:ℝ)^t/(2*δ))^(2*h) ≤ E := centered_part hd hu bp t
  have hp : (2:ℝ)^((r:ℝ) - (scale δ/log 2)*b*log ((t:ℝ)+2)/(t+1)) = 2^r*E := by
    rw [rpow_def_of_pos (by norm_num),← exp_log (show 0 < (2:ℝ)^r by positivity),log_pow]
    unfold E u
    rw [← exp_add]
    congr 1
    have h2 : 0 < log 2 := by positivity
    field_simp; ring
  apply (M.finite_bound hd hb (by positivity) hw h).trans
  rw [hp]
  have hterm : 2*((h:ℝ)/(2*δ^2*b))^h + C*b*((2:ℝ)^(-β*(b:ℝ)))*((2:ℝ)^t/(2*δ))^(2*h) ≤
      (6*exp 1+C)*b*E := by
    nlinarith only [hmain,mul_le_mul_of_nonneg_left herr (show 0 ≤ C*b by positivity),
      mul_le_mul_of_nonneg_left hb' (show 0 ≤ exp 1*E by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm
    (by positivity : 0 ≤ (2:ℝ)^r)) (by positivity : 0 ≤ 72*(b:ℝ)^2)).trans_eq
  ring
end AdaptiveSummary

/-- Theorem 2. The logarithm in the rate is natural; a factor `ln 2`
is absorbed by the positive constant `c`. The guarantee is uniform in
both resource budgets, including `t=0` and `t>b`. -/
theorem adaptive_summary (hw : WalshBound) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ (r t : ℕ) (M : AdaptiveSummary b r t),
      success b (fun x p => agrees δ (M.predict x) p) ≤
        C*(b:ℝ)^3 * (2:ℝ)^((r:ℝ)-c*b*log ((t:ℝ)+2)/(t+1)) := by
  obtain ⟨C,hc,h⟩ := hw
  refine ⟨AdaptiveSummary.scale δ / log 2,72*(6*exp 1+C),
    div_pos (AdaptiveSummary.scale_bounds hδ hδ').1 (by positivity),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 21] with b hb r t M
  apply M.optimize hb hδ hδ' hc
  intro a g hg
  exact (h b hb a g hg).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ sigma_pos.le sigma_lt_one.le))

/-- Inverse-polynomial success forces a summary of length at least
`c b log(t+2)/(t+1) - C log b`. -/
theorem adaptive_summary_lower (hw : WalshBound) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (A : ℝ) (hA : 0 ≤ A) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ b : ℕ in atTop, ∀ (r t : ℕ) (M : AdaptiveSummary b r t),
      (b:ℝ)^(-A) ≤ success b (fun x p => agrees δ (M.predict x) p) →
      c*b*log ((t:ℝ)+2)/(t+1) - C*log b ≤ r := by
  obtain ⟨c,C,hc,hC,he⟩ := adaptive_summary hw δ hδ hδ'
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨c,(A+4)/log 2,hc,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (log C))]
    with b hb h1 hl r t M hs
  have hp : 0 < (b:ℝ) := by exact_mod_cast h1
  have h := log_le_log (show 0 < (b:ℝ)^(-A) by positivity) (hs.trans (hb r t M))
  rw [log_rpow hp,log_mul (by positivity) (by positivity),log_mul hC.ne' (by positivity),
    log_pow,log_rpow (by norm_num)] at h
  push_cast at h
  change log C ≤ log b at hl
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < log 2)]
  linarith

#print axioms adaptive_summary
#print axioms adaptive_summary_lower
end SharedSummaries
