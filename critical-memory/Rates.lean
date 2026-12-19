module
public import Moments

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real
open scoped Topology

/-- The larger of the diffusion and finite-memory scales. -/
def scale (n B : ℝ) : ℝ := n / min (1+B) (√n)

/-- Numerical consequences of the two walk comparisons, prior to optimizing
    the auxiliary penalty. `B` is measured in nats. -/
structure Bounds (n B v K c d : ℝ) : Prop where
  coarse : d ≤ n*K
  upper : ∀ h u : ℝ, 0 < h → 0 ≤ u → h + 2*u ≤ B →
    d ≤ n*v/(2*h) + h/2 + u + n*exp (-u)
  lower : ∀ u : ℝ, 0 < u → n*v/(2*(B + 2*u + K)) ≤ d + (u + 2*n*exp (-u))
  floor : ∀ u : ℝ, 0 < u → c*√n ≤ d + (u + 2*n*exp (-u))

variable {n B v K c d : ℝ}

lemma Bounds.scale_upper (h : Bounds n B v K c d) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hv : 0 < v) (hK : 0 ≤ K) : d ≤ (2*K+2*v+10) * scale n B := by
  let t := min (1+B) (√n)
  have ht : 1 ≤ t := le_min (by linarith) (by simpa using Real.sqrt_le_sqrt hn)
  have ht0 : 0 < t := by linarith
  have htB : t ≤ 1+B := min_le_left _ _
  have hts : t ≤ √n := min_le_right _ _
  have ht2 : t^2 ≤ n := (pow_le_pow_left₀ ht0.le hts 2).trans_eq (Real.sq_sqrt (by linarith))
  have htn : t ≤ n/t := (le_div_iff₀ ht0).mpr (by nlinarith)
  change d ≤ _ * (n/t)
  rcases le_total t 2 with hsmall | hbig
  · have hnt : n ≤ 2*(n/t) := by rw [← mul_div_assoc, le_div_iff₀ ht0]; nlinarith
    nlinarith only [h.coarse, mul_le_mul_of_nonneg_right hnt hK,
      show 0 ≤ n/t by exact ht0.le.trans htn, mul_nonneg hv.le (ht0.le.trans htn)]
  have hmain := h.upper (t/4) (t/8) (by positivity) (by positivity) (by linarith)
  have he : exp (-(t/8)) ≤ 8/t := by
    rw [exp_neg, show 8/t = (t/8)⁻¹ by ring]
    exact (inv_le_inv₀ (exp_pos _) (show 0 < t/8 by positivity)).mpr
      (by linarith [Real.add_one_le_exp (t/8)])
  have hi : n*v/(2*(t/4)) = 2*v*(n/t) := by ring
  have hj : n*exp (-(t/8)) ≤ 8*(n/t) := by
    apply (mul_le_mul_of_nonneg_left he (show 0 ≤ n by linarith)).trans_eq; ring
  nlinarith only [hmain, hi, hj, htn, ht0, mul_nonneg hK (ht0.le.trans htn)]

private lemma log_budget {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 2 * log (k * √(m:ℝ)) ≤ a * √(m:ℝ) := by
  have hs : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (Real.isLittleO_log_id_atTop.bound (show 0 < a/(2*k) by positivity))
  filter_upwards [(hs.const_mul_atTop hk).eventually ht, eventually_gt_atTop 0] with m hm hm0
  have hm' : 0 < (m:ℝ) := by positivity
  simp only [id,Real.norm_eq_abs, abs_of_pos (show 0 < k*√(m:ℝ) by positivity)] at hm
  have he : a / (2*k) * (k*√(m:ℝ)) = a * √(m:ℝ) / 2 := by field_simp
  linarith [le_abs_self (log (k * √(m:ℝ)))]

theorem scale_lower (hv : 0 < v) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, ∀ B d : ℝ, 0 ≤ B →
      Bounds m B v K c d → a * scale m B ≤ d := by
  let δ := min c (v / (2*(7+K)))
  have hδ : 0 < δ := lt_min hc (by positivity)
  let k := 2 + 8/δ
  have hk : 1 < k := by unfold k; linarith [show 0 < 8/δ by positivity]
  have hk0 : 0 < k := by linarith
  have hδk : 8 ≤ δ*k := by unfold k; rw [mul_add,mul_div_cancel₀ _ hδ.ne']; linarith
  let a := δ/(4*k)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [log_budget hk0 ha, eventually_ge_atTop 1] with m hl hm B d hB h
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  let t := min (1+B) (√(m:ℝ))
  have ht : 1 ≤ t := le_min (by linarith) (by simpa using Real.sqrt_le_sqrt hn)
  have ht0 : 0 < t := by linarith
  have hs : t ≤ √(m:ℝ) := min_le_right _ _
  have hm2 : (√(m:ℝ))^2 = m := Real.sq_sqrt (by positivity)
  have htm : √(m:ℝ) ≤ m/t := (le_div_iff₀ ht0).mpr (by nlinarith)
  let u := 2 * log (k*t)
  have hu : 0 < u := mul_pos (by norm_num) (log_pos (by nlinarith))
  have huo : u ≤ a * (m/t) := by
    refine le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_left htm ha.le))
    unfold u; gcongr
  have hexp : exp (-u) = 1 / (k*t)^2 := by
    unfold u; rw [exp_neg, two_mul, exp_add,exp_log (by positivity),sq,one_div]
  have her : 2*m*exp (-u) ≤ a * (m/t) := by
    rw [hexp]; unfold a; field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ δ*k by positivity)]
  have key : (δ/k)*(m/t) ≤ d + (u + 2*m*exp (-u)) := by
    rcases le_total (1+B) (√(m:ℝ)) with hsmall | hbig
    · have he : t = 1+B := min_eq_left hsmall
      have hub : u ≤ 2*k*t := by unfold u; linarith [Real.log_le_sub_one_of_pos (show 0 < k*t by positivity)]
      have hs1 : B+2*u+K ≤ (7+K)*k*t := by
        have hk1 : t ≤ k*t := by nlinarith
        nlinarith only [he,ht,hub,hk1,mul_le_mul_of_nonneg_left (ht.trans hk1) hK]
      apply le_trans _ (h.lower u hu)
      calc
        _ ≤ (v/(2*(7+K))/k)*(m/t) := by gcongr; exact min_le_right _ _
        _ = m*v/(2*((7+K)*k*t)) := by field_simp
        _ ≤ _ := by gcongr
    · have he : t = √(m:ℝ) := min_eq_right hbig
      have hmt : (m:ℝ)/t = √(m:ℝ) := by apply (div_eq_iff ht0.ne').mpr; rw [he, ← sq,hm2]
      rw [hmt]; apply le_trans _ (h.floor u hu)
      have hdc : δ ≤ c := min_le_left _ _
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (div_le_iff₀ hk0).mpr (by nlinarith)
  have hid : δ/k = 4*a := by unfold a; field_simp
  change a*(m/t) ≤ d
  rw [hid] at key
  nlinarith only [key,her,huo, mul_nonneg ha.le (ht0.le.trans (hs.trans htm))]

/-- In the regime B → ∞ and B²/n → 0, both sides have the same leading constant. -/
theorem sharp_rate {b D : ℕ → ℝ} (h : ∀ n : ℕ, Bounds n (b n) v K c (D n))
    (hK : 0 ≤ K) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => b n ^ 2 / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => D n * b n / (n:ℝ)) atTop (𝓝 (v/2)) := by
  let u (n : ℕ) := 2 * log (b n)
  have hr : Tendsto (fun n => u n / b n) atTop (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb
    simpa [u,Function.comp_def,mul_div_assoc] using hl.const_mul 2
  have hi := hb.inv_tendsto_atTop
  have hu : Tendsto (fun n => v/(2*(1-2*(u n/b n))) + b n^2/(n:ℝ)/2 + (b n)⁻¹)
      atTop (𝓝 (v/2)) := by
    simpa using (((tendsto_const_nhds (x := v)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul 2) |>.const_mul 2)
      (by norm_num)).add (hs.div_const 2) |>.add hi)
  have hl : Tendsto (fun n => v/(2*(1+2*(u n/b n)+K*(b n)⁻¹)) -
      (u n/b n*(b n^2/(n:ℝ)) + 2*(b n)⁻¹)) atTop (𝓝 (v/2)) := by
    simpa using (((tendsto_const_nhds (x := v)).div
      ((((tendsto_const_nhds (x := (1:ℝ))).add (hr.const_mul 2)).add (hi.const_mul K)).const_mul 2)
      (by norm_num)).sub ((hr.mul hs).add (hi.const_mul 2)))
  have aux : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < b n ∧ 0 < u n ∧ 2*u n < b n ∧
      exp (-u n) = (b n ^ 2)⁻¹ := by
    filter_upwards [hb.eventually (eventually_gt_atTop 1), hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)), eventually_gt_atTop 0] with n hn ht hn0
    have hp : 0 < b n := by linarith
    refine ⟨by positivity,hp,mul_pos (by norm_num) (Real.log_pos hn),?_,?_⟩
    · change u n/b n < 1/2 at ht; rw [div_lt_iff₀ hp] at ht; linarith
    · unfold u; rw [exp_neg,two_mul,exp_add,exp_log hp,sq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [aux] with n hn
    obtain ⟨hn,hb',hu',_,he⟩ := hn
    have hm := (h n).lower (u n) hu'
    rw [he] at hm
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mpr hm) hb'.le) hn.le)
    apply le_of_eq
    have hd : 0 < b n + 2*u n + K := by positivity
    have eq : 1+2*(u n/b n)+K*(b n)⁻¹ = (b n+2*u n+K)/b n := by field_simp
    rw [eq]; field_simp
  · filter_upwards [aux] with n hn
    obtain ⟨hn,hb',hu',ht,he⟩ := hn
    have hm := (h n).upper (b n-2*u n) (u n) (by linarith) hu'.le (by linarith)
    rw [he] at hm
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hb'.le) hn.le).trans_eq
    have hd : 0 < b n-2*u n := by linarith
    have eq : 1-2*(u n/b n) = (b n-2*u n)/b n := by field_simp
    rw [eq]; field_simp; ring

end
end CriticalMemory
