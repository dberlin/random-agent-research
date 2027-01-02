module

public import SignedGate
public import SignedTiltGrid
public import SignedAverages

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedCalibration
open Real Set SignedTangent SignedLoss SignedCoupling SignedScore SignedGate

/-! # Calibration at the actual threshold

Eliminate the tilted parameter from the lower bound supplied by the
integrated survival estimate. Its correction to the denominator has the
right sign both for the threshold floor and for the angle comparison. -/

variable {n K t k r u : ℝ} {i : Input} {h : i.Ready}

private def denom (n K : ℝ) := K+1+1/n-K*(3*n^2+2*(n-K))/n^3

private theorem root_floor (hn : 3 < n) (hk : 1 < K) (hkn : K < n)
    (ht : t ∈ band n) (hr : H n t = K*L n t) : (K-1)^2 ≤ t^2*denom n K := by
  have hp : 0 < n := by linarith
  have hd : 0 < n-K := sub_pos.mpr hkn
  let κ := (n-1)*K/(n-K)
  have hk' : 0 < K := by linarith
  have hm : 0 < n-1 := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  have he := (root_bounds hn ht hk hkn hr (κ := κ) rfl).1
  rw [div_le_iff₀ (by positivity)] at he
  have h₁ : (κ-1)^2*((n-K)/n)^2 = (K-1)^2 := by unfold κ;field_simp;ring
  have h₂ : (κ+1+(κ^2+1)/n)*((n-K)/n)^2 = denom n K := by
    unfold κ denom;field_simp;ring
  rw [← h₁,← h₂,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem angle_bound (hn : 3 < n) (hk : 1 < K) (hkn : K < n)
    (ht : t ∈ band n) (hr : H n t = K*L n t) (htp : 0 < t) :
    (K+1-2*K*(1/n))/(K-1) ≤ 2/theta n K t := by
  have hp : 0 < n := by linarith
  have hk' : 0 < K := by linarith
  have hm : 0 < n-1 := by linarith
  have hl : 0 < n-2 := by linarith
  have hd : 0 < n-K := sub_pos.mpr hkn
  have hθ : 0 < theta n K t := by
    apply div_pos _ (c_pos hn ht)
    exact pos_of_mul_pos_right (by rw [root_C hn ht hr];exact htp)
      (mul_pos (C_pos hn ht) (L_pos hn ht)).le
  have hden : denom n K * ((n-2)/(n-1)) ≤ K+1-2*K*(1/n)-2*(K-1)/n := by
    rw [← sub_nonneg]
    have he : K+1-2*K*(1/n)-2*(K-1)/n-denom n K*((n-2)/(n-1)) =
        2*(n-K)*(K*(n-2)+n^2)/(n^3*(n-1)) := by unfold denom;field_simp;ring
    rw [he];positivity
  have hb := mul_le_mul_of_nonneg_right (root_floor hn hk hkn ht hr) (div_pos hl hm).le
  rw [mul_assoc] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hden (sq_nonneg t))
  rw [div_le_div_iff₀ (sub_pos.mpr hk) hθ,theta,← mul_div_assoc,div_le_iff₀ (c_pos hn ht),c]
  have he : (K+1-2*K*(1/n))*(n*(K-1)/(n-1))-2*(K-1) = (K-1)^2*((n-2)/(n-1)) := by
    field_simp;ring
  linear_combination he + hb'

lemma gamma_mono (hn : 3 < n) (hk : 1 < K) (hu : K ≤ u) (hr : 1/n ≤ r) :
    (u+1-2*u*r)/(u-1) ≤ (K+1-2*K*(1/n))/(K-1) := by
  have hp : 0 < n := by linarith
  have h : 0 < u := by linarith
  refine le_trans (div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*u)) _) (by linarith : 0 ≤ u-1)) ?_
  rw [div_le_div_iff₀ (sub_pos.mpr (hk.trans_le hu)) (sub_pos.mpr hk)]
  linarith only [mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr ((div_le_one hp).mpr (by linarith) : 1/n ≤ 1))]

lemma t₂_mono (hk : 1 < k) (hK : k ≤ K) (hr : 0 ≤ r) :
    (k-1)^2/(k+1+r) ≤ (K-1)^2/(K+1+r) := by
  have : 0 < k := by linarith
  have : 0 < K := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := sub_pos.mpr hk
  have h₂ := sub_pos.mpr (hk.trans_le hK)
  linarith only [mul_nonneg (sub_nonneg.mpr hK) (by positivity :
    0 ≤ (K-1)*(k-1)+(2+r)*((K-1)+(k-1)))]

lemma threshold_floor (hn : 3 < n) (hk : 1 < k) (hK : k ≤ K) (hkn : K < n)
    (ht : t ∈ band n) (hr : H n t = K*L n t) (hρ : 1/n ≤ r) :
    (k-1)^2/(k+1+r) ≤ t^2 := by
  have hp : 0 < n := by linarith
  have hK' : 0 < K := by linarith
  have hd : 0 < n-K := sub_pos.mpr hkn
  have hρ' : 0 ≤ r := le_trans (by positivity) hρ
  refine (t₂_mono hk hK hρ').trans ((div_le_iff₀ (by positivity)).mpr ?_)
  exact (root_floor hn (hk.trans_le hK) hkn ht hr).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (by positivity)).trans (add_le_add le_rfl hρ)) (sq_nonneg _))

private lemma correction {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ t) :
    1/(0.795*t)-1/t^2 ≤ 1/(0.795*s)-1/s^2 := by
  have h₁ : 0 < s := by linarith
  have h₂ : 0 < t := by linarith
  have hp : 0 ≤ s*t-0.795*(s+t) := by nlinarith only [hs,ht]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hp]

/-- Calibration for a finite endpoint `u`, expressed entirely through scalar
bounds. No relation between `u` and `n` is needed. -/
theorem of_band {p : Band} (hn : 322 ≤ n) (hρ : 1/n ≤ p.r)
    (hK : p.k ≤ K) (hu : K ≤ u) (hkn : K < n) (ht : t ∈ band n)
    (hr : H n t = K*L n t) (hf : 4 ≤ p.t₂) (hg : 1 ≤ p.γ)
    (hg' : p.γ ≤ (u+1-2*u*p.r)/(u-1)) (hv : p.ν ≤ 2)
    (hc : 1+1/(0.795*√p.t₂)-1/p.t₂+p.r+√u*p.r/0.795 ≤ p.ν) :
    Data p n t K ((K-1)/(n-1)) := by
  have hn' : 3 < n := by linarith
  have hn₀ : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hk' := p.hk.trans_le hK
  have hk₀ : 0 < K := by linarith
  have hk₁ := sub_pos.mpr hk'
  have ht₂ : p.t₂ ≤ t^2 := threshold_floor hn' p.hk hK hkn ht hr hρ
  have htp : 0 < t := by
    have he := root_eq hn' ht hr
    have hv : 0 < R n n t := div_pos (q_pos hn₀ (by linarith) ht) (J_pos hn₀ (by linarith) ht)
    have htK : 0 < K*t := pos_of_mul_pos_left
      (by rw [he];exact div_pos (mul_pos hn₀ hk₁) hm : 0 < K*t*R n n t) hv.le
    exact pos_of_mul_pos_right htK hk₀.le
  have hs : 2 ≤ √p.t₂ := le_sqrt_of_sq_le (by linarith only [hf])
  have hst : √p.t₂ ≤ t := sqrt_le_iff.mpr ⟨htp.le,ht₂⟩
  refine ⟨hn,ht,by linarith,ht₂,hρ,hr,rfl,⟨by positivity,(div_le_one hm).mpr (by linarith)⟩,
    hg,(hg'.trans (gamma_mono hn' hk' hu hρ)).trans (angle_bound hn' hk' hkn ht hr htp),
    hv,le_trans ?_ hc⟩
  have htK : t ≤ √u := by
    have hlt : 0 < n*(K-1)/(n-1)-t^2 := pos_of_mul_pos_right
      (by rw [root_C hn' ht hr];exact htp) (mul_pos (C_pos hn' ht) (L_pos hn' ht)).le
    apply le_sqrt_of_sq_le
    refine (sub_pos.mp hlt).le.trans (le_trans ?_ hu)
    rw [div_le_iff₀ hm];linarith
  have hcorr := correction hs hst
  rw [sq_sqrt p.t₂_pos.le] at hcorr
  have he : t/(0.795*n) ≤ √u*p.r/0.795 := by
    rw [show t/(0.795*n) = t*(1/n)/0.795 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul htK hρ (by positivity) (by positivity)) (by norm_num)
  unfold D1
  linarith only [hcorr,he,hρ]

lemma radius (hb : i.b.Range) (h : i.Ready) : (i.band h).r ≤ 1/200 := by
  have hN : (200:ℝ) ≤ i.b.N := by exact_mod_cast hb.dim
  exact one_div_le_one_div_of_le (by norm_num) hN

lemma floor (hb : i.b.Range) (h : i.Ready) : 4.49 ≤ (i.band h).t₂ := by
  have hk : 7 ≤ (i.band h).k := by
    have he : (28:ℝ) ≤ i.b.first := by exact_mod_cast hb.start
    change (7:ℝ) ≤ i.b.first/4
    linarith
  refine le_trans ?_ (t₂_mono (by norm_num : (1:ℝ) < 7) hk (i.band h).hr.le)
  rw [le_div_iff₀ (by have := (i.band h).hr; positivity)]
  linarith only [radius hb h]

theorem data (hp : i.Pass h) (hb : i.b.Range) (hn : 322 ≤ n) (hN : (i.b.N:ℝ) ≤ n)
    (hK : K ∈ Icc i.b.k i.b.u) (ht : t ∈ band n) (hr : H n t = K*L n t) :
    Data (i.band h) n t K ((K-1)/(n-1)) := by
  have hN' : (200:ℝ) ≤ i.b.N := by exact_mod_cast hb.dim
  have hρ : 1/n ≤ (i.band h).r :=
    one_div_le_one_div_of_le (by linarith only [hN'] : (0:ℝ) < i.b.N) hN
  have hkn : K < n := by
    have he : (i.b.stop:ℝ) ≤ 480 := by exact_mod_cast hb.stop
    have hu : K ≤ (i.b.stop:ℝ)/4 := hK.2
    linarith
  exact of_band (u := i.u.val) hn hρ hK.1 hK.2 hkn ht hr (by linarith only [floor hb h])
    h.hγ.le le_rfl hp.nu.le (le_max_left _ _)

def test {n : ℕ} {budget : ℝ} (hp : i.Pass h) (hb : i.b.Range) (hn : 322 ≤ (n:ℝ))
    (hN : (i.b.N:ℝ) ≤ n) (hk : 18 ≤ K) (hK : K ∈ Icc i.b.k i.b.u) (ht : t ∈ band n)
    (hr : H n t = K*L n t) (hbudget : budget ≤ (i.band h).μ) :
    SignedAverages.Test n t K budget ((i.band h).finite i.u.val h.hu.le) :=
  let w := data hp hb hn hN hK ht hr
  ⟨i.band h,11,2.3,by norm_num,by norm_num,hbudget,hp.small,hp.large,_,w,
    ⟨hK.1,hp.slope,hp.price⟩,SignedTiltGrid.test w (radius hb h) (floor hb h) hk,
    .inr ⟨i.u.val,h.hu.le,rfl,rfl,rfl,by linarith,hK.2⟩⟩

end SphericalCovering.SignedCalibration
