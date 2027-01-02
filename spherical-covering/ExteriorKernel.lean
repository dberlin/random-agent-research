module

public import ExteriorCenter

@[expose] public section

namespace SphericalCovering.AngularLoss.Exterior.Kernel
open Finset Real MeasureTheory ConeTransfer
noncomputable section

variable {n : ℕ} {K T : ℝ} {s : Strip}
local notation "I" => Set.Icc (0:ℝ) 1

/-- On the diagonal the term proportional to the deformation vanishes. -/
def F (n : ℕ) (K c : ℝ) (H : ℝ → ℝ) (T : ℝ) :=
  tangentValue n c (axis n K T) - diagonalCorrection n K T (axis n K T) H

def j (n : ℕ) (K : ℝ) (C b : ℝ → ℝ) (T : ℝ) :=
  rayAverage n (axis n K T) fun y =>
    let S := rayS n K T (axis n K T) y
    rayY n K (axis n K T) y * C S - b S

/-- Extension used only outside the interval of possible exit statistics. -/
def clip (T : ℝ) := max 0 (min T 1)

lemma clip_mem (T : ℝ) : clip T ∈ I :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma clip_eq (hT : T ∈ I) : clip T = T := by
  rw [clip,min_eq_left hT.2,max_eq_right hT.1]

lemma clip_continuous : Continuous clip := by unfold clip; fun_prop

private lemma kernel_integrable (hn : 3 < (n:ℝ)) {x : ℝ} (hx : x ∈ SignedTangent.band n) :
    IntegrableOn (angularKernel n x) (Set.Ioi (0:ℝ)) := by
  by_contra h
  exact (mass_pos_ray hn hx).ne' (integral_undef h)

private lemma kernel_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ‖angularKernel n x y‖ ≤ ‖angularKernel n 0 y‖ := by
  unfold angularKernel
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) _

private lemma coord_bound (hn : 0 < (n:ℝ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (angularZ n x y,y*angularZ n x y) ∈ I ×ˢ Set.Icc (0:ℝ) √n := by
  let v := 1 + (2*x*y+y^2)/(n:ℝ)
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  have hv' : 0 < √v := sqrt_pos.mpr (zero_lt_one.trans_le hv)
  have hz₁ : angularZ n x y ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hv)
  have hz₀ : 0 ≤ angularZ n x y := inv_nonneg.mpr (sqrt_nonneg _)
  refine ⟨⟨hz₀,hz₁⟩,mul_nonneg hy.le hz₀,?_⟩
  change y * (√v)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ hv']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hn.le,sq_sqrt (zero_le_one.trans hv)]
  unfold v
  rw [mul_add,mul_div_cancel₀ _ hn.ne']
  linarith only [hn,mul_nonneg hx hy.le]

/-- A common majorant for all regular rays is the zero-exit kernel times
one bound on the compact box of the three arguments T,Z,yZ. -/
private lemma continuous_integral (hs : s.Covers n K) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f) : Continuous (fun T =>
      let u := clip T
      let x := axis n K u
      ∫ y in Set.Ioi (0:ℝ), f (u,angularZ n x y,y*angularZ n x y) * angularKernel n x y) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hn' : 0 < (n:ℝ) := by linarith
  have h0 : (0:ℝ) ∈ SignedTangent.band n :=
    ⟨neg_neg_of_pos (sqrt_pos.mpr hn'),sqrt_pos.mpr hn'⟩
  have hi := kernel_integrable hn h0
  let x := fun T => axis n K (clip T)
  have hx (T) := (axis_band hs (clip_mem T)).1
  have hc : Continuous x := by have := clip_continuous; unfold x axis; fun_prop
  have hb : IsCompact (I ×ˢ I ×ˢ Set.Icc (0:ℝ) √n) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := hb.bddAbove_image hf.abs.continuousOn
  have hu := clip_continuous
  let U := fun T y => f (clip T,angularZ n (x T) y,y*angularZ n (x T) y) * angularKernel n (x T) y
  change Continuous (fun T => ∫ y in Set.Ioi (0:ℝ), U T y)
  refine continuous_of_dominated (bound := fun y => M * ‖angularKernel n 0 y‖) ?_ ?_
    (hi.norm.const_mul M) ?_
  · intro T
    have hz : Measurable (angularZ n (x T)) := by unfold angularZ; fun_prop
    have hk := kernel_integrable hn (axis_band hs (clip_mem T)).2
    exact (show Measurable (fun y => f (clip T,angularZ n (x T) y,y*angularZ n (x T) y)) by
      fun_prop).aestronglyMeasurable.mul hk.aestronglyMeasurable
  · intro T
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    have hz := coord_bound hn' (hx T) (show 0 < y from hy)
    have h : |f (clip T,angularZ n (x T) y,y*angularZ n (x T) y)| ≤ M :=
      hM ⟨_,⟨clip_mem T,hz⟩,rfl⟩
    unfold U
    rw [norm_mul,Real.norm_eq_abs (f _)]
    exact mul_le_mul h (kernel_bound (hx T) hy) (norm_nonneg _) ((abs_nonneg _).trans h)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  have hv (T) : 0 < 1 + (2*x T*y + y^2)/(n:ℝ) := by
    have : 0 ≤ x T := hx T
    positivity
  have hv' : Continuous (fun T => 1 + (2*x T*y + y^2)/(n:ℝ)) := by fun_prop
  have hz : Continuous (fun T => angularZ n (x T) y) :=
    hv'.sqrt.inv₀ (fun T => (sqrt_pos.mpr (hv T)).ne')
  have hk : Continuous (fun T => angularKernel n (x T) y) :=
    hv'.rpow_const (fun T => Or.inl (hv T).ne')
  exact (hf.comp (hu.prodMk (hz.prodMk (continuous_const.mul hz)))).mul hk

/-- Regular expectation of any continuous observable of exit, column and mean. -/
def average (n : ℕ) (K : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (T : ℝ) :=
  rayAverage n (axis n K T) fun y =>
    f (T,rayY n K (axis n K T) y,rayS n K T (axis n K T) y)

theorem continuous_average (hs : s.Covers n K) {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun T => average n K f (clip T)) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  let U := fun p : ℝ × ℝ × ℝ => f (p.1,√K*p.2.2,p.1*p.2.1 + √K*p.2.2/n)
  have hu := continuous_integral hs (show Continuous U by unfold U; fun_prop)
  have hm : Continuous (fun T => angularM n (axis n K (clip T))) := by
    simpa only [angularM,one_mul] using continuous_integral hs
      (show Continuous (fun _ : ℝ × ℝ × ℝ => (1:ℝ)) from continuous_const)
  simpa only [U,average,rayAverage,rayS,rayY,mul_assoc] using
    hu.div₀ hm (fun T => (mass_pos_ray hn (axis_band hs (clip_mem T)).2).ne')

lemma continuous_price (hs : s.Covers n K) (c : ℝ) :
    Continuous (fun T => tangentValue n c (axis n K (clip T))) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hx : Continuous (fun T => axis n K (clip T)) := by
    have := clip_continuous
    unfold axis
    fun_prop
  exact continuous_const.div ((SignedTangent.q_cont n hm).comp hx)
    (fun T => (SignedTangent.q_pos (by linarith : 0 < (n:ℝ)) hm
      (axis_band hs (clip_mem T)).2).ne')

variable (hs : s.Covers n K) (c : ℝ) {H C b g : ℝ → ℝ}
  (hH : Continuous H) (hC : Continuous C) (hb : Continuous b) (hg : Continuous g)

include hs hH in
lemma continuous_F : Continuous (fun T => F n K c H (clip T)) :=
  (continuous_price hs c).sub (continuous_average hs
    (f := fun p => (p.2.2-p.2.1)*H p.2.2) (by fun_prop))

include hs hC hb in
lemma continuous_j : Continuous (fun T => j n K C b (clip T)) :=
  continuous_average hs (f := fun p => p.2.1*C p.2.2-b p.2.2) (by fun_prop)

/-- Actual regular-exit price and auxiliary fields, with no assumed
regularity or diagonal identities for those two functions. -/
def fields (hs : s.Covers n K) (c : ℝ) {H C b g : ℝ → ℝ}
    (hH : Continuous H) (hC : Continuous C) (hb : Continuous b) (hg : Continuous g) : Fields where
  H := H
  C := C
  b := b
  F := fun T => F n K c H (clip T)
  g := g
  j := fun T => j n K C b (clip T)
  hH := hH
  hC := hC
  hb := hb
  hF := continuous_F hs c hH
  hg := hg
  hj := continuous_j hs hC hb

lemma fields_F (hT : T ∈ I) : (fields hs c hH hC hb hg).F T = F n K c H T := by
  change F n K c H (clip T) = _
  rw [clip_eq hT]

lemma fields_j (hT : T ∈ I) : (fields hs c hH hC hb hg).j T = j n K C b T := by
  change j n K C b (clip T) = _
  rw [clip_eq hT]

theorem regularF : (fields hs c hH hC hb hg).RegularF n K c :=
  fun _ hT => fields_F hs c hH hC hb hg hT

theorem diagonal : ∀ T ∈ I, (fields hs c hH hC hb hg).cost n K c T (axis n K T) = 0 :=
  (fields hs c hH hC hb hg).diagonal hs (regularF hs c hH hC hb hg)

local notation "D₀" => (0 : Operator (Fin n))
local notation "d₀" => regularD n K
local notation "a₀" => regularA n K
local notation "W" => angularW D₀ d₀ a₀ K
local notation "S" => angularS D₀ d₀ a₀ K
local notation "τ" => exitT D₀ d₀ a₀ K

/-- This price uses the ratio of the full ray to the positive ray
*after* taking the radial integral. -/
theorem radial_price (hn : 3 < (n:ℝ)) {x : ℝ} (hx : x ∈ SignedTangent.band n) :
    tangentValue n c x = c * radialRayRatio n x := by
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hxx : x^2 < (n:ℝ) := sub_pos.mp (SignedTangent.rad_pos (by linarith) hx)
  have h := radialRayRatio_eq hn' hxx (c * (2 * angularM n 0))
  rw [mul_div_cancel_right₀ _ (mul_pos two_pos (angularM_zero_pos hn')).ne'] at h
  exact (tangentValue_eq hn hx c).trans h.symm

include hs in
theorem F_price (H : ℝ → ℝ) (hT : T ∈ I) :
    F n K c H T + diagonalCorrection n K T (axis n K T) H =
      c * radialRayRatio n (axis n K T) := by
  rw [F,sub_add_cancel]
  exact radial_price c (by linarith [hs.1]) (axis_band hs hT).2

include hs

private lemma good_exit (i : Fin n) {f : ℝ → ℝ} (hf : Continuous f) :
    Good (fun w => f (τ i w)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hf.abs.continuousOn
  exact exit_good (Fields.regular_geometry hs) hf.measurable (M := M) (fun t ht => hM ⟨t,ht,rfl⟩) i

private lemma mean_clip (i : Fin n) (f : ℝ → ℝ) :
    mean D₀ K (fun w => f (τ i w)) = mean D₀ K (fun w => f (clip (τ i w))) := by
  have g₀ := Fields.regular_geometry hs
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  rw [clip_eq (exitT_bounds g₀.signed g₀.pos hw i)]

private lemma cond_exit {i : Fin n} {w : Fin n → ℝ} (hw : Deleted i w) (f : ℝ → ℝ) :
    ConeTransfer.cond D₀ K i w (fun u => f (τ i u)) = f (τ i w) := by
  have g₀ := Fields.regular_geometry hs
  refine Eq.trans ?_ (cond_const g₀ hw (f (τ i w)))
  unfold ConeTransfer.cond rayAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  rw [(ray_coords g₀ hw hy).1]

/-- Cap-price transfer at each label, not merely after summing over labels. -/
theorem price_transfer (i : Fin n) :
    mean D₀ K (fun w => tangentValue n c (axis n K (τ i w))) =
      c * rayMean (regularForm n K) i := by
  have g₀ := Fields.regular_geometry hs
  rw [← regular_form hs, mean_clip hs i (fun T => tangentValue n c (axis n K T))]
  refine transfer_eq g₀ i (good_exit hs i (continuous_price hs c)) c ?_
  intro w hw
  rw [cond_exit hs hw (fun T => tangentValue n c (axis n K (clip T))),
    clip_eq (exitT_bounds g₀.signed g₀.pos hw.nonneg i),regular_exitX _ _ g₀.pos]
  rfl

theorem radial_transfer (i : Fin n) :
    mean D₀ K (fun w => radialRayRatio n (axis n K (τ i w))) =
      rayMean (regularForm n K) i := by
  have g₀ := Fields.regular_geometry hs
  have he := price_transfer hs 1 i
  rw [one_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  rw [radial_price 1 g₀.dim (axis_band hs (exitT_bounds g₀.signed g₀.pos hw i)).2,one_mul]

/-- Disintegrating a continuous observable in the regular law really gives
the expectation of its normalized scalar kernel on the exit directions. -/
theorem average_transfer (i : Fin n) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    mean D₀ K (fun w => average n K (fun p => f p.2) (τ i w)) =
      mean D₀ K (fun w => f (W w i,S w)) := by
  have g₀ := Fields.regular_geometry hs
  let A := average n K (fun p => f p.2)
  let U := fun w => A (clip (τ i w))
  let V := fun w => f (W w i,S w)
  have hU : Good U := good_exit hs i (continuous_average hs (hf.comp continuous_snd))
  have hV : Good V :=
    angular_good g₀ (f := fun u => f (u i,(∑ k, u k)/n)) (by fun_prop)
  have he := transfer_eq g₀ i (hU.add ((Good.const (-1)).mul hV)) 0 (by
    intro w hw
    have he : ConeTransfer.cond D₀ K i w V = A (τ i w) := by
      unfold ConeTransfer.cond A average rayAverage
      rw [regular_exitX _ _ g₀.pos]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      obtain ⟨_,hY,_,hS,_⟩ := ray_coords g₀ hw hy
      unfold V
      rw [hY,hS,regular_exitX _ _ g₀.pos]
      rfl
    rw [cond_add g₀ hw hU ((Good.const (-1)).mul hV),cond_mul,he]
    unfold U
    rw [cond_exit hs hw (fun T => A (clip T)),clip_eq (exitT_bounds g₀.signed g₀.pos hw.nonneg i),
      tangentValue,zero_mul,zero_div,neg_one_mul,add_neg_cancel])
  rw [mean_add g₀ hU ((Good.const (-1)).mul hV),mean_mul,zero_mul,neg_one_mul] at he
  refine (mean_clip hs i A).trans ?_
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)

include hC hb in
theorem j_transfer (i : Fin n) :
    (fields hs c hH hC hb hg).jMean D₀ K i =
      mean D₀ K (fun w => W w i*C (S w)-b (S w)) := by
  have g₀ := Fields.regular_geometry hs
  refine Eq.trans ?_ (average_transfer hs i
    (f := fun p => p.1*C p.2-b p.2) (by fun_prop))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  rw [fields_j hs c hH hC hb hg (exitT_bounds g₀.signed g₀.pos hw i)]
  rfl

include hH in
theorem F_transfer (i : Fin n) :
    mean D₀ K (fun w => (fields hs c hH hC hb hg).F (τ i w)) +
      mean D₀ K (fun w => (S w-W w i)*H (S w)) = c * rayMean (regularForm n K) i := by
  have g₀ := Fields.regular_geometry hs
  let φ := fields hs c hH hC hb hg
  let A := average n K (fun p => (p.2.2-p.2.1)*H p.2.2)
  have ha : Continuous (fun T => A (clip T)) :=
    continuous_average hs (f := fun p => (p.2.2-p.2.1)*H p.2.2) (by fun_prop)
  have hU := good_exit hs i ha
  have hV := good_exit hs i φ.hF
  rw [← average_transfer hs i (f := fun p => (p.2-p.1)*H p.2) (by fun_prop),
    mean_clip hs i A,← mean_add g₀ hV hU,← price_transfer hs c]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  unfold φ
  rw [fields_F hs c hH hC hb hg (exitT_bounds g₀.signed g₀.pos hw i),
    clip_eq (exitT_bounds g₀.signed g₀.pos hw i)]
  change (F n K c H (τ i w) + diagonalCorrection n K (τ i w) (axis n K (τ i w)) H) * _ = _
  rw [F,sub_add_cancel]

include hH in
/-- Exchangeability and the pointwise sum identity center the regular
correction separately at each label. -/
theorem regular_centered (i : Fin n) :
    mean D₀ K (fun w => (S w-W w i)*H (S w)) = 0 := by
  have g₀ := Fields.regular_geometry hs
  let U := fun k w => (S w-W w k)*H (S w)
  let f := fun p : ℝ × ℝ => (p.2-p.1)*H p.2
  have hf : Continuous f := by unfold f; fun_prop
  let A := average n K (fun p => f p.2)
  have he (k) : mean D₀ K (U k) = mean D₀ K (U i) := by
    change mean D₀ K (fun w => f (W w k,S w)) = mean D₀ K (fun w => f (W w i,S w))
    rw [← average_transfer hs k hf,← average_transfer hs i hf]
    have h := regular_density_perm d₀ a₀ K (Equiv.swap k i)
      (fun w => exitField D₀ d₀ a₀ K A w i)
    dsimp only at h
    simp only [exitField_perm,Equiv.swap_apply_right,mul_comm (density _ _ _)] at h
    exact h
  have hU (k) : Good (U k) :=
    angular_good g₀ (f := fun v => f (v k,(∑ j, v j)/n)) (by fun_prop)
  have hz : ∑ k, mean D₀ K (U k) = 0 := by
    unfold mean
    rw [← integral_finsetSum _ (fun k _ => mean_int g₀ (hU k))]
    simp only [U,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      angularS,mul_div_cancel₀ _ g₀.hn.ne',sub_self,zero_mul,integral_zero]
  rw [sum_congr rfl (fun k _ => he k),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left g₀.hn.ne'

/-- The canonical F field alone realizes the full regular cap price. -/
theorem F_mean (i : Fin n) :
    mean D₀ K (fun w => (fields hs c hH hC hb hg).F (τ i w)) =
      c * rayMean (regularForm n K) i := by
  have h := F_transfer hs c hH hC hb hg i
  rwa [regular_centered hs hH i,add_zero] at h

end
end SphericalCovering.AngularLoss.Exterior.Kernel
