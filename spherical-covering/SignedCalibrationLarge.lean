module

public import SignedCalibration
public import SignedGateLarge

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedCalibrationLarge
open Real Set SignedTangent SignedLoss SignedCoupling SignedGate SignedCalibration

/-! # Large signed calibration

At dimension 400 the sign of a secant of `D1` is the sign of a
symmetric expression. On `[1.88,7]` this sign is negative; above 7 the
sign expression increases from one consecutive secant to the next.
The final row uses 400 only for the chord, not as a cutoff on `K`. -/

variable {n K t x y : ℝ} {i : Large} {h : i.ready}

private def sign (x y : ℝ) := x*y/400-1+0.795/x+0.795/y

private lemma secant (hx : 0 < x) (hy : 0 < y) :
    D1 400 y-D1 400 x = (y-x)*sign x y/(0.795*x*y) := by
  unfold D1 sign
  field_simp
  ring

private lemma low (hx : 1.88 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7) :
    D1 400 y ≤ D1 400 x := by
  have hp : 0 < x := by linarith
  have hq := hp.trans_le hxy
  have hs : sign x y ≤ 0 := by
    have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.795)
      (by norm_num : (0:ℝ) < 1.88) hx
    have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.795) hp hxy
    unfold sign
    linarith only [mul_le_mul (hxy.trans hy) hy hq.le (by norm_num),ha,hb]
  rw [← sub_nonpos,secant hp hq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hxy) hs) (by positivity)

private lemma high (hx : 7 ≤ x) (hxt : x ≤ t) (hty : t ≤ y) :
    D1 400 t ≤ max (D1 400 x) (D1 400 y) := by
  have hp : 0 < x := by linarith
  have hq := hp.trans_le hxt
  have hr := hq.trans_le hty
  have hs : sign x t ≤ sign t y := by
    have hl : 318 ≤ x*t*y := by
      have hv := mul_le_mul (mul_le_mul hx (hx.trans hxt) (by norm_num) hp.le)
        ((hx.trans hxt).trans hty) (by norm_num) (mul_pos hp hq).le
      linarith only [hv]
    unfold sign
    field_simp
    linarith only [mul_nonneg hq.le
      (mul_nonneg (sub_nonneg.mpr (hxt.trans hty)) (sub_nonneg.mpr hl))]
  rcases le_total (sign x t) 0 with h|h
  · apply le_max_of_le_left
    rw [← sub_nonpos,secant hp hq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hxt) h) (by positivity)
  apply le_max_of_le_right
  rw [← sub_nonneg,secant hq hr]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hty) (h.trans hs)) (by positivity)

theorem chord (hx : 1.88 ≤ x) (hxt : x ≤ t) (hty : t ≤ y) :
    D1 400 t ≤ max (D1 400 x) (D1 400 y) := by
  rcases le_total t 7 with ht|ht
  · exact le_max_of_le_left (low hx hxt ht)
  rcases le_total 7 x with h|h
  · exact high h hxt hty
  exact (high le_rfl ht hty).trans (max_le_max (low hx h le_rfl) le_rfl)

private theorem tail (hn : 400 ≤ n) (ht : t ∈ band n) (ht' : 20 ≤ t) :
    1+D1 n t ≤ 1.155 := by
  have hp : 0 < n := by linarith
  have hq : 0 < t := by linarith
  have he : t/(0.795*n) ≤ 1/(0.795*t) := by
    have hl := rad_pos hp ht
    unfold rad at hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hl]
  have hf : 1/(0.795*t) ≤ 1/(0.795*20) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold D1
  linarith only [he,hf,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 400) hn,
    show 0 ≤ 1/t^2 by positivity]

private lemma edges (hi : i ∈ Large.rows) : 6 ≤ i.k.val ∧ i.k.val < i.u.val ∧
    i.u.val ≤ 400 ∧ (i.first = 100 → i.u.val = 400) := by
  change 6 ≤ (i.first:ℝ) ∧ (i.first:ℝ) < i.stop ∧ (i.stop:ℝ) ≤ 400 ∧
    (i.first = 100 → (i.stop:ℝ) = 400)
  simp only [Large.rows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> norm_num

lemma floor (hi : i ∈ Large.rows) (h : i.ready) : 1.88^2 ≤ (i.band h).t₂ := by
  exact le_trans (by norm_num : (1.88:ℝ)^2 ≤ (6-1)^2/(6+1+1/400))
    (t₂_mono (by norm_num : (1:ℝ) < 6) (edges hi).1 (by norm_num : (0:ℝ) ≤ 1/400))

private lemma gamma (hi : i ∈ Large.rows) (h : i.ready) (hn : 400 ≤ n) (hk : 6 ≤ K)
    (hkn : K < n) (hu : K ≤ i.u.val ∨ i.first = 100) :
    1 ≤ (i.band h).γ ∧ (i.band h).γ ≤ (K+1-2*K*(1/n))/(K-1) := by
  change 1 ≤ i.γ.val ∧ i.γ.val ≤ _
  unfold Large.γ
  split_ifs with hi'
  · change (1:ℝ) ≤ 1 ∧ 1 ≤ _
    refine ⟨le_rfl,?_⟩
    rw [le_div_iff₀ (by linarith : 0 < K-1)]
    have h₁ : K*(1/n) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_one (by linarith)];exact hkn.le
    linarith only [h₁]
  have he := edges hi
  have hK := hu.resolve_right hi'
  refine ⟨?_,gamma_mono (by linarith) (by linarith) hK
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 400) hn)⟩
  change 1 ≤ (i.u.val+1-2*i.u.val*(1/400))/(i.u.val-1)
  rw [le_div_iff₀ (by linarith : 0 < i.u.val-1)]
  linarith only [he.2.2.1]

private lemma cost (hp : i.Pass h) (hi : i ∈ Large.rows) (hn : 400 ≤ n)
    (hu : K ≤ i.u.val ∨ i.first = 100) (ht : t ∈ band n) (htK : t ≤ √K)
    (hst : √(i.band h).t₂ ≤ t) : 1+D1 n t ≤ (i.band h).ν := by
  have hs : 1.88 ≤ √(i.band h).t₂ := le_sqrt_of_sq_le (floor hi h)
  have ht₀ : 0 < t := by linarith
  by_cases htu : t ≤ √i.u.val
  · have he : D1 n t ≤ D1 400 t := by
      unfold D1
      exact add_le_add (add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) hn))
        (div_le_div_of_nonneg_left ht₀.le (by norm_num) (by linarith))
    refine (add_le_add le_rfl (he.trans (chord hs hst htu))).trans ?_
    rw [← le_sub_iff_add_le']
    apply max_le
    · have h₁ := hp.left
      change 1+(1/(0.795*√(i.band h).t₂)-1/(√(i.band h).t₂)^2+1/400+
        √(i.band h).t₂*(1/400)/0.795) ≤ (i.band h).ν at h₁
      unfold D1
      linear_combination h₁
    have h₂ := hp.right
    change 1+(1/(0.795*√i.u.val)-1/(√i.u.val)^2+1/400+√i.u.val*(1/400)/0.795) ≤
      (i.band h).ν at h₂
    unfold D1
    linear_combination h₂
  have hf := hu.resolve_left fun hK => htu (htK.trans (sqrt_le_sqrt hK))
  have hsqrt : √(400:ℝ) = 20 := by
    rw [show (400:ℝ) = 20^2 by norm_num,sqrt_sq (by norm_num)]
  rw [(edges hi).2.2.2 hf,hsqrt] at htu
  refine (tail hn ht (le_of_not_ge htu)).trans ?_
  change 1.155 ≤ i.ν.val
  simp only [Large.ν,Large.γ,hf,ite_false,ite_true,show ¬(100:ℕ) < 50 by decide,
    show ¬(100:ℕ) = 50 by decide]
  change (1.155:ℝ) ≤ 1155/1000*1
  norm_num

theorem data (hp : i.Pass h) (hi : i ∈ Large.rows) (hn : 400 ≤ n) (hk : 6 ≤ K)
    (hkn : K < n) (hl : i.k.val ≤ K) (hu : K ≤ i.u.val ∨ i.first = 100)
    (ht : t ∈ band n) (hr : H n t = K*L n t) :
    Data (i.band h) n t K ((K-1)/(n-1)) := by
  have hn' : 3 < n := by linarith
  have hn₀ : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hk' : 1 < K := by linarith
  have hρ : 1/n ≤ (i.band h).r := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 400) hn
  have ht₂ : (i.band h).t₂ ≤ t^2 := threshold_floor hn' (i.band h).hk hl hkn ht hr hρ
  have htp : 0 < t := by
    have he := root_eq hn' ht hr
    have hv : 0 < R n n t := div_pos (q_pos hn₀ (by linarith) ht) (J_pos hn₀ (by linarith) ht)
    have htK : 0 < K*t := pos_of_mul_pos_left
      (by rw [he];exact div_pos (mul_pos hn₀ (sub_pos.mpr hk')) hm : 0 < K*t*R n n t) hv.le
    exact pos_of_mul_pos_right htK (by linarith)
  have hst := sqrt_le_iff.mpr ⟨htp.le,ht₂⟩
  have hs : 1.88 ≤ √(i.band h).t₂ := le_sqrt_of_sq_le (floor hi h)
  obtain ⟨hg,hg'⟩ := gamma hi h hn hk hkn hu
  have htK : t ≤ √K := by
    have hlt : 0 < n*(K-1)/(n-1)-t^2 := pos_of_mul_pos_right
      (by rw [root_C hn' ht hr];exact htp) (mul_pos (C_pos hn' ht) (L_pos hn' ht)).le
    apply le_sqrt_of_sq_le
    refine (sub_pos.mp hlt).le.trans ?_
    rw [div_le_iff₀ hm];linarith
  exact ⟨by linarith,ht,by linarith,ht₂,hρ,hr,rfl,
    ⟨div_nonneg (by linarith) hm.le,(div_le_one hm).mpr (by linarith)⟩,
    hg,hg'.trans (angle_bound hn' hk' hkn ht hr htp),hp.nu,cost hp hi hn hu ht htK hst⟩

variable {N : ℕ} {budget : ℝ}

def test (hp : i.Pass h) (hi : i ∈ Large.rows) (hn : 400 ≤ (N:ℝ)) (hk : 6 ≤ K)
    (hkn : K < N) (hl : i.k.val ≤ K) (hu : K ≤ i.u.val ∨ i.first = 100)
    (ht : t ∈ band N) (hr : H N t = K*L N t) (hbudget : budget ≤ (i.band h).μ) :
    SignedAverages.Test N t K budget (i.band h).large :=
  let w := data hp hi hn hk hkn hl hu ht hr
  ⟨i.band h,16,5.6,by norm_num,by norm_num,hbudget,hp.small,hp.large,_,w,
    ⟨hl,hp.slope,hp.price⟩,.inl ⟨rfl,rfl,le_rfl,floor hi h,hk,hkn⟩,.inl ⟨rfl,rfl,rfl⟩⟩

theorem choose (hn : 400 ≤ (N:ℝ)) (hk : 6 ≤ K) (hkn : K < N)
    (ht : t ∈ band N) (hr : H N t = K*L N t) :
    ∃ i ∈ Large.rows, ∃ h : i.ready, i.Pass h ∧ i.k.val ≤ K ∧
      (K ≤ i.u.val ∨ i.first = 100) ∧ (K ≤ SignedGaussianTable.upper i.k.val ∨ 50 ≤ i.k.val) ∧
      i.R.val = ((SignedGaussianTable.select i.k.val).target:ℝ)/10000000 ∧
      ∀ b ≤ (i.band h).μ, Nonempty (SignedAverages.Test N t K b (i.band h).large) := by
  obtain ⟨i,hi,hl,hu,hv⟩ := Large.choose hk
  obtain ⟨h,hp⟩ := i.table hi
  exact ⟨i,hi,h,hp,hl,hu,hv,i.price_eq hi,fun _ hb => ⟨test hp hi hn hk hkn hl hu ht hr hb⟩⟩

end SphericalCovering.SignedCalibrationLarge
