module

public import SignedCoupling

@[expose] public section

/-! # Negative exits: checking only the lower endpoint of a band

The lower root estimate controls the angle. A secant estimate for the
square root and an exact rational difference replace the two derivative
arguments and give tests at the single parameter `p.k`. -/
noncomputable section
namespace SphericalCovering.SignedNegative
open Real Set SignedTangent SignedLoss SignedScore SignedCoupling

variable {p : Band} {n t K a k r l : ℝ}

/-- The coefficient `m'` of the negative-exit bound. -/
def m (r K : ℝ) := (0.5-r)*K+0.5

def endpoint (r l K : ℝ) := 0.795*min (l*m r K*K/(K-1)-1) (l*m r K)-√K

lemma below_dimension (w : Data p n t K a) : K < n := by
  have hn := w.dim_pos
  have hc := c_pos hn w.threshold
  have he : n*a < n := by
    have h : n*c n t = n-t^2 := by
      unfold c
      field_simp
    linarith only [w.angle_id,h,mul_le_mul_of_nonneg_right w.angle_range.2 hc.le,
      mul_pos (show 0 < n-2 by linarith) hc]
  have ha : a < 1 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ n)
    simpa using he
  rw [w.param,div_lt_one (by linarith)] at ha
  linarith

lemma threshold_upper (w : Data p n t K a) : t ≤ √K := by
  have hn := w.dim_pos
  have h : a*(n-1) = K-1 := by rw [w.param,div_mul_cancel₀ _ (by linarith)]
  apply le_sqrt_of_sq_le
  linarith only [h,w.angle_id,w.range.2,mul_nonneg w.angle_range.1
    (c_pos hn w.threshold).le]

private lemma root_comparison {κ : ℝ} (hn : 3 < n) (hk : 1 < κ)
    (ha : a = (κ-1)/(n+κ-1)) (ht : (κ-1)^2/(κ+1+(κ^2+1)/n) ≤ t^2) :
    (κ+1)*(n*a-t^2) ≤ 2*(κ-1)*c n t := by
  have hp : 0 < n := by linarith
  have hk' : 0 < κ := by linarith
  have hd : 0 < n+κ-1 := by linarith
  let T := (κ-1)^2/(κ+1+(κ^2+1)/n)
  have he : 2*(κ-1)*(1-T/n)-(κ+1)*(n*a-T) =
      2*(κ-1)^2*(2*κ+n)/((n+κ-1)*(κ^2+κ*n+n+1)) := by
    rw [ha]
    unfold T
    field_simp
    ring
  have hs : 0 ≤ κ+1-2*(κ-1)/n := by
    rw [sub_nonneg,div_le_iff₀ hp]
    nlinarith only [hn,hk]
  have h : 0 ≤ 2*(κ-1)*(1-T/n)-(κ+1)*(n*a-T) := he.ge.trans' (by positivity)
  have hid : 2*(κ-1)*c n t-(κ+1)*(n*a-t^2) =
      2*(κ-1)*(1-T/n)-(κ+1)*(n*a-T)+(κ+1-2*(κ-1)/n)*(t^2-T) := by unfold c; ring
  exact sub_nonneg.mp (hid.ge.trans' (add_nonneg h (mul_nonneg hs (sub_nonneg.mpr ht))))

/-- The angle comparison uses the actual integrated root sandwich, not a
uniform angular estimate as input. -/
theorem angle (w : Data p n t K a) (hk : 1 < K) : m p.r K ≤ (K-1)/theta n K t := by
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hkn := below_dimension w
  have hd : 0 < n-K := by linarith
  let κ := (n-1)*K/(n-K)
  have hκ : 1 < κ := by
    unfold κ
    rw [lt_div_iff₀ hd]
    nlinarith only [hp,hk]
  have hD : 0 < n+κ-1 := by linarith
  have ha : a = (κ-1)/(n+κ-1) := by
    rw [w.param,eq_div_iff hD.ne']
    unfold κ
    field_simp
    ring
  have hK : K = n*κ/(n+κ-1) := by
    rw [eq_div_iff hD.ne']
    unfold κ
    field_simp
    ring
  have ht := (root_bounds hn w.threshold hk hkn w.root (κ := κ) rfl).1
  have hθ : 0 < theta n K t := by
    by_contra! h
    exact (p.hγ.trans_le w.angle).not_ge (div_nonpos_of_nonneg_of_nonpos (by norm_num) h)
  have hl : (κ+1)*theta n K t ≤ 2*(κ-1) := by
    apply le_of_mul_le_mul_right _ (c_pos hn w.threshold)
    rw [mul_assoc,show theta n K t*c n t = n*a-t^2 by linarith only [w.angle_id]]
    exact root_comparison hn hκ ha ht
  have hE : m (1/n) K = (n-1)/(2*(n+κ-1))*(κ+1) := by
    rw [m,hK]
    field_simp
    ring
  have hF : K-1 = (n-1)/(2*(n+κ-1))*(2*(κ-1)) := by rw [hK]; field_simp; ring
  have hs : m p.r K ≤ m (1/n) K := add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left w.rho _) (by linarith)) le_rfl
  apply hs.trans
  rw [le_div_iff₀ hθ,hE,hF,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

private lemma rational_step (hr : 0 ≤ r) (hk : 1 < k) (hkK : k ≤ K) :
    (0.5-r-1/(k-1)^2)*(K-k) ≤ m r K*K/(K-1)-m r k*k/(k-1) := by
  have hk' : 0 < k-1 := by linarith
  have hK' : 0 < K-1 := by linarith
  have h : (1-r)/((k-1)*(K-1)) ≤ 1/(k-1)^2 := by
    apply le_trans (div_le_div_of_nonneg_right (sub_le_self _ hr) (by positivity))
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hk'.le
  have he : m r K*K/(K-1)-m r k*k/(k-1) = (0.5-r-(1-r)/((k-1)*(K-1)))*(K-k) := by
    unfold m
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (sub_nonneg.mpr hkK)

/-- Simultaneous secant estimate for both terms of the minimum. -/
theorem endpoint_le (hr : 0 ≤ r) (hk : 1 < k) (hkK : k ≤ K) (hl : 0 ≤ l)
    (hs : 1/(2*√k) ≤ 0.795*l*(0.5-r-1/(k-1)^2)) :
    endpoint r l k ≤ endpoint r l K := by
  have hp : 0 < k := by linarith
  have hK : 0 < K := hp.trans_le hkK
  have hrt : √K-√k ≤ 1/(2*√k)*(K-k) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (√K-√k),sq_sqrt hp.le,sq_sqrt hK.le]
  have hs' := hrt.trans (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hkK))
  have ha : 0.795*(l*m r k*k/(k-1)-1)-√k ≤ 0.795*(l*m r K*K/(K-1)-1)-√K := by
    have h := mul_le_mul_of_nonneg_left (rational_step hr hk hkK) hl
    rw [mul_sub l,← mul_div_assoc,← mul_div_assoc,← mul_assoc l (m r K),
      ← mul_assoc l (m r k)] at h
    linarith only [hs',h]
  have hb : 0.795*(l*m r k)-√k ≤ 0.795*(l*m r K)-√K := by
    have h := mul_nonneg (mul_nonneg hl (by positivity : 0 ≤ 1/(k-1)^2)) (sub_nonneg.mpr hkK)
    unfold m
    linarith only [hs',h]
  unfold endpoint
  rw [mul_min_of_nonneg _ _ (by norm_num),mul_min_of_nonneg _ _ (by norm_num),
    ← min_sub_sub_right,← min_sub_sub_right]
  exact min_le_min ha hb

/-- All numerical tests use `p.k` only. The endpoint inequality is the
pair of bracket tests written as one minimum. -/
structure Test (_w : Data p n t K a) : Prop where
  lower : p.k ≤ K
  slope : 1/(2*√p.k) ≤ 0.795*(p.ν/p.γ)*(0.5-p.r-1/(p.k-1)^2)
  price : (p.ν/p.γ + 2.02*p.r)/√p.t₂ ≤ endpoint p.r (p.ν/p.γ) p.k

theorem Test.gate {w : Data p n t K a} (h : Test w) : Data.NegativeGate p n t K := by
  have hk := p.hk.trans_le h.lower
  have hp : 0 < p.k := by linarith only [p.hk]
  have hν : 0 < p.ν := by
    rcases p.hν.eq_or_lt with he|he
    · have hs := h.slope
      rw [← he,zero_div,mul_zero,zero_mul] at hs
      exact (not_le_of_gt (by positivity) hs).elim
    exact he
  have hl := div_pos hν p.hγ
  have ht : 0 < p.t₂ := by
    have hk' : 0 < p.k-1 := by linarith only [p.hk]
    have hr := p.hr
    unfold Band.t₂
    positivity
  have hscale : √p.t₂ ≤ scale n t := by
    apply (sqrt_le_iff.mpr ⟨w.t_pos.le,w.t₂⟩).trans
    rw [scale,le_div_iff₀ (c_pos w.dim_pos w.threshold)]
    have hn : 0 < n := by linarith only [w.dim]
    exact mul_le_of_le_one_right w.t_pos.le (sub_le_self _ (by positivity))
  refine ⟨hν,m p.r K,hk,angle w hk,?_⟩
  have he := h.price.trans (endpoint_le p.hr.le p.hk h.lower hl.le h.slope)
  unfold endpoint at he
  have hcost := he.trans (sub_le_sub_left (threshold_upper w) _)
  have hnonneg := (div_pos (add_pos hl (by have := p.hr; positivity)) (sqrt_pos_of_pos ht)).le.trans hcost
  rw [div_le_iff₀ (sqrt_pos_of_pos ht),mul_comm _ (√p.t₂)] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_right hscale hnonneg)

end SphericalCovering.SignedNegative
end
