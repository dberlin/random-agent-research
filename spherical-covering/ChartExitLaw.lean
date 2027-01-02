module

public import SignedTangent

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartConcentration
open Real Set SignedTangent

variable {N c : ℝ} {m n : ℕ}

private lemma cos_rad (hN : 0 < N) (v : ℝ) :
    rad N (√N*cos v) = N*sin v^2 := by
  rw [rad, mul_pow,sq_sqrt hN.le,sin_sq]
  ring

private lemma cos_density (hN : 0 < N) (hm : 2 < m) {v : ℝ} (hv : v ∈ Icc (0:ℝ) π) :
    f N m (√N*cos v) = N^(((m:ℝ)-2)/2)*sin v^(m-2) := by
  rw [f, cos_rad hN, mul_rpow hN.le (sq_nonneg _),
    ← rpow_natCast_mul (sin_nonneg_of_mem_Icc hv),
    show (↑(2:ℕ):ℝ)*(((m:ℝ)-2)/2) = ↑(m-2:ℕ) by rw [Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; ring,
    rpow_natCast]

/-- The same unnormalized cap integral in the two coordinate systems,
including the full sphere at `c = -1`. -/
theorem q_exitI (hN : 0 < N) (hm : 2 < m) (hc : c ∈ Icc (-1:ℝ) 1) :
    q N m (√N*c) = (√N*N^(((m:ℝ)-2)/2))*exitI m c := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := arccos c)
    (f := fun v => √N*cos v) (f' := fun v => √N*(-sin v))
    (fun v _ => (hasDerivAt_cos v).const_mul _) (by fun_prop)
    (f_cont N (show (2:ℝ) < m by exact_mod_cast hm))
  rw [cos_zero,mul_one,cos_arccos hc.1 hc.2] at h
  conv_rhs at h => rw [intervalIntegral.integral_symm]
  rw [q,← neg_inj,← h,exitI,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (arccos_nonneg _)]
  intro v hv
  dsimp only [Function.comp_apply]
  rw [cos_density hN hm ⟨hv.1,hv.2.trans (arccos_le_pi _)⟩,
    show m-1 = m-2+1 by omega, pow_succ]
  ring

private lemma J_exit (hN : 0 < N) (hm : 2 < m) (hc : c ∈ Icc (-1:ℝ) 1) :
    J N m (√N*c) = N*N^(((m:ℝ)-2)/2)*sin (arccos c)^m/m := by
  have ha : arccos c ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  conv_lhs => rw [J,← cos_arccos hc.1 hc.2, cos_rad hN, cos_density hN hm ha]
  have hp : sin (arccos c)^m = sin (arccos c)^2*sin (arccos c)^(m-2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ m)]
  rw [hp]; ring

theorem mean_exitH (hN : 0 < N) (hm : 2 < m) (hc : c ∈ Ioo (-1:ℝ) 1) :
    J N m (√N*c) / q N m (√N*c) = √N * exitH m c := by
  rw [J_exit hN hm (Ioo_subset_Icc_self hc),q_exitI hN hm (Ioo_subset_Icc_self hc),exitH]
  have hs := sqrt_pos_of_pos hN
  have hp := Real.rpow_pos_of_pos hN (((m:ℝ)-2)/2)
  have hi := exitI_pos m hc.2
  have hm' : 0 < (m:ℝ) := by positivity
  field_simp
  ring_nf
  simp [sq_sqrt hN.le,mul_comm]

lemma band_cos (hN : 0 < N) (hc : c ∈ Ioo (-1:ℝ) 1) : √N*c ∈ band N := by
  have hs := sqrt_pos_of_pos hN
  constructor
  · simpa using mul_lt_mul_of_pos_left hc.1 hs
  · simpa using mul_lt_mul_of_pos_left hc.2 hs

variable (hn : 3 < n)
include hn

lemma H_cos (hc : c ∈ Ioo (-1:ℝ) 1) : H n (√(n:ℝ)*c) = √(n:ℝ)*exitH (n-1) c := by
  simpa only [H,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using
    mean_exitH (by positivity : 0 < (n:ℝ)) (by omega : 2 < n-1) hc

lemma R_cos (hc : c ∈ Ioo (-1:ℝ) 1) : R n n (√(n:ℝ)*c) = (√(n:ℝ)*exitH n c)⁻¹ := by
  rw [← mean_exitH (by positivity) (by omega) hc,inv_div,R]

lemma L_cos (hc : c ∈ Ioo (-1:ℝ) 1) : L n (√(n:ℝ)*c) = √(n:ℝ)*exitEll n c := by
  have hs : 0 < √(n:ℝ) := by positivity
  rw [L_formula,H_cos hn hc,R_cos hn hc,exitEll,mul_inv]
  simp only [div_eq_mul_inv]
  rw [show ((n:ℝ)-1) * (n:ℝ)⁻¹ * (√(n:ℝ)*c) * ((√(n:ℝ))⁻¹*(exitH n c)⁻¹) =
    ((n:ℝ)-1)*(n:ℝ)⁻¹*c*(exitH n c)⁻¹ by field_simp]
  ring

theorem q_total : q n (n-1) (-√(n:ℝ)) = 2 * q n (n-1) 0 := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hc := f_cont (n:ℝ) (show (2:ℝ) < n-1 by linarith)
  have he := intervalIntegral.integral_comp_neg (f n (n-1))
    («a» := 0) (b := √(n:ℝ))
  simp only [f,rad,neg_sq,neg_zero] at he
  unfold q
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-√(n:ℝ)) 0) (hc.intervalIntegrable 0 √(n:ℝ))]
  change (∫ z in (-√(n:ℝ))..0, f n (n-1) z) + (∫ z in (0:ℝ)..√(n:ℝ), f n (n-1) z) = _
  unfold f rad
  rw [← he,two_mul]

lemma psi_cos (hc : c ∈ Ioo (-1:ℝ) 1) :
    q n (n-1) (√(n:ℝ)*(-1)) / q n (n-1) (√(n:ℝ)*c) = exitPsi n c := by
  have hN : 0 < (n:ℝ) := by positivity
  rw [show (n:ℝ)-1 = ↑(n-1:ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one],
    q_exitI hN (by omega) ⟨le_rfl,by norm_num⟩,q_exitI hN (by omega) (Ioo_subset_Icc_self hc),
    mul_div_mul_left _ _ (by positivity),exitPsi]

/-- No sign restriction on the exit. Compare with a later point and use
`x R(x) < 1` there. -/
theorem ell_lower (hc : c ∈ Ioo (-1:ℝ) 1) : (n:ℝ)⁻¹ ≤ exitEll n c := by
  have hn' : 3 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs := sqrt_pos_of_pos hp
  let x := √(n:ℝ)*c
  have hx : x ∈ band n := band_cos hp hc
  apply le_of_not_gt
  intro h
  have hh : n*L n x < √(n:ℝ) := by
    dsimp [x]; rw [L_cos hn hc]
    calc
      _ < n*(√(n:ℝ)*(n:ℝ)⁻¹) := by gcongr
      _ = _ := by field_simp
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx.2 hh)
  obtain ⟨hxy,hly⟩ := max_lt_iff.mp hy
  have hym : y ∈ band n := ⟨hx.1.trans hxy,hy'⟩
  have hH : y < H n y := by
    rw [H,lt_div_iff₀ (q_pos hp (by linarith) hym)]
    exact sub_pos.mp (A_pos hp (by linarith : (2:ℝ) < n-1) hym)
  have hR : y*R n n y < 1 := by
    rw [R,← mul_div_assoc,div_lt_one (J_pos hp (by linarith) hym)]
    exact sub_pos.mp (A_pos hp (by linarith : (2:ℝ) < n) hym)
  have hle := (order hn' hx hym hxy.le).2.2
  rw [L_formula] at hle
  have hmul : 1 ≤ (n:ℝ)*(1-((n:ℝ)-1)/n*y*R n n y) := by
    rw [show (n:ℝ)*(1-((n:ℝ)-1)/n*y*R n n y) = n-((n:ℝ)-1)*(y*R n n y) by field_simp]
    nlinarith
  linarith only [hH,hly,mul_le_mul_of_nonneg_left hle hp.le,
    mul_le_mul_of_nonneg_left hmul (H_pos hn' hym).le]

lemma slope_cos (hc : c ∈ Ioo (-1:ℝ) 1) :
    SignedTangent.slope n (√(n:ℝ)*c) = exitSlope n c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs := sqrt_pos_of_pos hp
  have hx := band_cos hp hc
  have hh : 0 < exitH n c := by
    have hm : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hj := div_pos (J_pos hp hm hx) (q_pos hp hm hx)
    rw [mean_exitH hp (by omega : 2 < n) hc] at hj
    exact pos_of_mul_pos_right hj hs.le
  have he (x : ℝ) (hy : x ∈ band n) :
      SignedTangent.slope n x = (R n n x-L n x)/(H n x-x) := by
    have hn' : 3 < (n:ℝ) := by exact_mod_cast hn
    have hq := q_pos hp (show (2:ℝ) < n-1 by linarith) hy
    unfold SignedTangent.slope gap A L H
    rw [← div_div_div_cancel_right₀ hq.ne' (q n (n-1) x * R n n x - I n x)
      (J n (n-1) x - x*q n (n-1) x)]
    congr 1
    · rw [sub_div,mul_div_cancel_left₀ _ hq.ne']
    · rw [sub_div,mul_div_cancel_right₀ _ hq.ne']
  rw [he _ hx,R_cos hn hc,L_cos hn hc,H_cos hn hc,exitSlope,kappaTwo,
    ← mul_sub,div_mul_eq_div_div,div_mul_eq_div_div]
  congr 1
  field_simp
  simp [sq_sqrt hp.le]
  ring

theorem ell_tangent {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    0 ≤ exitEll n c-exitEll n t + exitSlope n t*(exitH (n-1) c-exitH (n-1) t) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h := tangentL (show 3 < (n:ℝ) by exact_mod_cast hn) (band_cos hp ht) (band_cos hp hc)
  rw [L_cos hn hc,L_cos hn ht,slope_cos hn ht,H_cos hn hc,H_cos hn ht] at h
  apply nonneg_of_mul_nonneg_right _ (sqrt_pos_of_pos hp)
  linarith only [h]

omit hn in
private lemma rise {g : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, ∃ d, HasDerivAt g d z ∧ 0 ≤ d) : g x ≤ g y := by
  have hc : ContinuousOn g (Icc x y) := by
    intro z hz
    obtain ⟨_,h',_⟩ := hd z hz
    exact h'.continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc _ _ (left_mem_Icc.mpr h)
    (right_mem_Icc.mpr h) h
  · intro z hz
    obtain ⟨_,h',_⟩ := hd z (interior_subset hz)
    exact h'.differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨_,h',hd'⟩ := hd z (interior_subset hz)
    rwa [h'.deriv]

/-- The scalar test for half the normalized second derivative with respect
to the standardized first moment. `A' = -q` avoids a second differentiation
of the inverse cap function. -/
def Curvature (N t x k : ℝ) : Prop :=
  ∀ z ∈ uIcc t x, 2*k*speed N z ≤ q N (N-1) t*q N (N-1) z/A N (N-1) z^2

omit hn in
theorem price_curvature {t x k : ℝ} (hN : 3 < N) (ht : t ∈ band N) (hx : x ∈ band N)
    (h : Curvature N t x k) :
    k*(H N x-H N t)^2 ≤ q N (N-1) t/q N (N-1) x-1-priceSlope N t*(H N x-H N t) := by
  have hp : 0 < N := by linarith
  have hm : 2 < N-1 := by linarith
  let Q := q N (N-1) t
  let d := fun z => Q/A N (N-1) z - 2*k*(H N z-H N t)
  let g := fun z => Q/q N (N-1) z - priceSlope N t*(H N z-H N t) - k*(H N z-H N t)^2
  have hin : uIcc t x ⊆ band N := by
    intro z hz
    exact ⟨(lt_min ht.1 hx.1).trans_le hz.1,hz.2.trans_lt (max_lt ht.2 hx.2)⟩
  have hd {a b : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ uIcc t x) : d a ≤ d b := by
    refine rise hab fun z hz => ⟨_,?_,sub_nonneg.mpr (h z (hs hz))⟩
    have hmz := hin (hs hz)
    exact (((hasDerivAt_const z Q).div (A_deriv hp hm hmz) (A_pos hp hm hmz).ne').sub
      (((H_deriv hN hmz).sub_const _).const_mul (2*k))).congr_deriv (by dsimp [Q]; ring)
  have hg (z : ℝ) (hz : z ∈ band N) :
      HasDerivAt g ((d z-priceSlope N t)*speed N z) z := by
    have hh := (H_deriv hN hz).sub_const (H N t)
    refine ((((hasDerivAt_const z Q).div (q_deriv N z hm) (q_pos hp hm hz).ne').sub
      (hh.const_mul (priceSlope N t))).sub ((hh.pow 2).const_mul k)).congr_deriv ?_
    dsimp [d,speed]
    have ha := A_pos hp hm hz
    have hq := q_pos hp hm hz
    field_simp
    ring
  have he : d t = priceSlope N t := by simp [d,priceSlope,Q]
  suffices g t ≤ g x by
    dsimp [g,Q] at this
    rw [div_self (q_pos hp hm ht).ne',sub_self,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sub_zero] at this
    linarith only [this]
  rcases le_total t x with htx|hxt
  · apply rise htx
    intro z hz
    have hi : Icc t x ⊆ uIcc t x := by rw [uIcc_of_le htx]
    have hdz := hd hz.1 ((Icc_subset_Icc le_rfl hz.2).trans hi)
    rw [he] at hdz
    exact ⟨_,hg z (hin (hi hz)),mul_nonneg (sub_nonneg.mpr hdz) (speed_pos hN (hin (hi hz))).le⟩
  apply neg_le_neg_iff.mp
  refine rise (g := fun z => -g z) hxt ?_
  intro z hz
  have hi : Icc x t ⊆ uIcc t x := by rw [uIcc_of_ge hxt]
  have hdz := hd hz.2 ((Icc_subset_Icc hz.1 le_rfl).trans hi)
  rw [he] at hdz
  exact ⟨_,(hg z (hin (hi hz))).neg,neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdz) (speed_pos hN (hin (hi hz))).le)⟩

theorem psi_tangent {t k : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1)
    (h : Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (k/n)) :
    k*(exitH (n-1) c-exitH (n-1) t)^2 ≤ exitPsi n c/exitPsi n t-1-
      1/(exitH (n-1) t-t)*(exitH (n-1) c-exitH (n-1) t) := by
  have hn' : 3 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs := sqrt_pos_of_pos hp
  have ht' := band_cos hp ht
  have hc' := band_cos hp hc
  have hq := q_pos hp (show (2:ℝ) < n-1 by linarith) ht'
  have htotal : 0 < q n (n-1) (√(n:ℝ)*(-1)) := by
    rw [show (n:ℝ)-1 = ↑(n-1:ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one],
      q_exitI hp (by omega) ⟨le_rfl,by norm_num⟩]
    exact mul_pos (by positivity) (exitI_pos _ (by norm_num))
  have he := price_curvature hn' ht' hc' h
  have hd : priceSlope n (√(n:ℝ)*t) = 1/(H n (√(n:ℝ)*t)-√(n:ℝ)*t) := by
    rw [priceSlope,A,H,div_sub' hq.ne',div_div_eq_mul_div,one_mul,mul_comm (q _ _ _)]
  rw [hd,H_cos hn ht,H_cos hn hc,← mul_sub,← mul_sub,mul_pow,sq_sqrt hp.le,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  rw [← psi_cos hn hc,← psi_cos hn ht,div_div_div_cancel_left₀ _ _ htotal.ne']
  rwa [one_div,mul_inv,show (√(n:ℝ))⁻¹ * (exitH (n-1) t-t)⁻¹ *
    (√(n:ℝ)*(exitH (n-1) c-exitH (n-1) t)) =
      1/(exitH (n-1) t-t)*(exitH (n-1) c-exitH (n-1) t) by rw [one_div]; field_simp] at he

open MeasureTheory Module
open scoped RealInnerProductSpace
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {μ : Measure Ω} {b : Basis (Fin n) ℝ E} {a p : Fin n → ℝ}

/-- Only cap support and a one-dimensional curvature bound are needed
besides the identities of the exit distribution. In particular the law
need not be supported on nonnegative cosines. -/
theorem exitLaw_of_curvature {t k : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hk : 0 ≤ k)
    (htest : multiplier n t * ((n+1:ℝ)/(n:ℝ)^2) ≤
      2*exitH (n-1) t * (1/(exitH (n-1) t-t) + 2*k*exitH (n-1) t))
    (x : Fin n → Ω → ℝ)
    (hs : ∀ i, ∀ᵐ ω ∂μ, x i ω ∈ Ioo (-1:ℝ) 1 ∧
      Curvature n (√(n:ℝ)*t) (√(n:ℝ)*x i ω) (k/n))
    (ih : ∀ i, Integrable (fun ω => exitH (n-1) (x i ω)) μ)
    (il : ∀ i, Integrable (fun ω => exitEll n (x i ω)) μ)
    (ip : ∀ i, Integrable (fun ω => exitPsi n (x i ω)) μ)
    (mh : ∀ i, (∫ ω, exitH (n-1) (x i ω) ∂μ) = ⟪b i, b.equivFun.symm a⟫)
    (ml : ∀ i, (∫ ω, exitEll n (x i ω) ∂μ) = a i)
    (mp : ∀ i, (∫ ω, exitPsi n (x i ω) ∂μ) = p i)
    (hp : ∑ i, p i = price (basisForm b))
    (hm : ∀ i, ⟪b i, b.equivFun.symm a⟫ * a i ≤ (n + 1 : ℝ)/(n : ℝ)^2) :
    ExitLaw μ x b (referenceAt (by omega) ht hk htest) a p := by
  have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) ht.1,ht.2⟩
  refine ⟨ih,il,ip,mh,ml,mp,hp,hm,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · filter_upwards [hs i] with ω hω using ell_lower hn hω.1
  · filter_upwards [hs i] with ω hω using ell_tangent hn ht' hω.1
  · filter_upwards [hs i] with ω hω
    have hpos := (referenceAt (by omega : 3 ≤ n) ht hk htest).bpos
    change 0 < exitSlope n t at hpos
    have haux := (referenceAt (by omega : 3 ≤ n) ht hk htest).lpos
    change 0 < exitEll n t at haux
    have hht := ht.1.trans_lt (exitH_bounds (by omega : 0 < n-1) ht).1
    have he := add_pos haux (mul_pos hht hpos)
    change k*(exitH (n-1) (x i ω)-exitH (n-1) t)^2 ≤ exitPsi n (x i ω)/exitPsi n t-1-
      multiplier n t*(exitEll n t+exitH (n-1) t*exitSlope n t)*(exitH (n-1) (x i ω)-exitH (n-1) t)
    rw [multiplier,← div_div,div_mul_cancel₀ _ he.ne']
    exact psi_tangent hn ht' hω.1 hω.2

end SphericalCovering.ChartConcentration
