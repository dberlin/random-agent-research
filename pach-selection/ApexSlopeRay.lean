module

public import ApexSlope

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope
open MeasureTheory Real Filter Set Topology

/-- Rationalized positive root. `H` is the height, `G` the squared
transverse dilation. The denominator stays positive for `H < 2`. -/
def rad (H G : ℝ) (b : Radius) := 1 + (2/H - 1)*G*b.val

def den (H G : ℝ) (b : Radius) := √(rad H G b) + 1 - H

def root (H G : ℝ) (b : Radius) := (2-H) / den H G b

variable {H G : ℝ} {k : ℕ}

private theorem rad_ge (hh : 0 < H) (hh' : H < 2) (hg : 0 < G) (b : Radius) :
    1 ≤ rad H G b := by
  have e : 0 ≤ 2/H - 1 := sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by linarith))
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg e hg.le) b.property.1)

private theorem den_ge (hh : 0 < H) (hh' : H < 2) (hg : 0 < G) (b : Radius) :
    2-H ≤ den H G b := by
  have := sqrt_le_sqrt (rad_ge hh hh' hg b)
  rw [sqrt_one] at this
  unfold den
  linarith

theorem root_spec (hh : 0 < H) (hh' : H < 2) (hg : 0 < G) (b : Radius) :
    0 < root H G b ∧ root H G b ≤ 1 ∧
      (1-H+H*root H G b)^2 + G*root H G b^2*b.val = 1 := by
  have h := den_ge hh hh' hg b
  have d : 0 < den H G b := by linarith
  refine ⟨div_pos (by linarith) d,(div_le_one d).mpr h,?_⟩
  have e := sq_sqrt (show 0 ≤ rad H G b by linarith [rad_ge hh hh' hg b])
  have r : H * (√(rad H G b))^2 = H + (2-H)*G*b.val := by
    rw [e,rad]
    field_simp
  unfold root
  field_simp
  unfold den
  linear_combination (H - 2) * r

theorem root_zero (b : Radius) : root 1 1 b = s b := by
  norm_num [root,den,rad,s,one_div]

private def speed (H G Y c : ℝ) (b : Radius) :=
  ((-Y*H)*den H G b - (2-H)*
    ((((-2*(Y*H)/H^2)*G+(2/H-1)*(c*G))*b.val)/(2*√(rad H G b))-Y*H)) / (den H G b)^2

private theorem root_deriv (Y c t : ℝ) (ht : exp (t*Y) < 2) (b : Radius) :
    HasDerivAt (fun u => root (exp (u*Y)) (exp (u*c)) b)
      (speed (exp (t*Y)) (exp (t*c)) Y c b) t := by
  have h (a : ℝ) : HasDerivAt (fun u => exp (u*a)) (a*exp (t*a)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).mul_const a).exp
  have d : 0 < den (exp (t*Y)) (exp (t*c)) b :=
    lt_of_lt_of_le (by linarith) (den_ge (exp_pos _) ht (exp_pos _) b)
  have r : 0 < rad (exp (t*Y)) (exp (t*c)) b :=
    lt_of_lt_of_le one_pos (rad_ge (exp_pos _) ht (exp_pos _) b)
  have hinv := (hasDerivAt_const t (2:ℝ)).div (h Y) (exp_pos _).ne'
  have hq := ((hinv.sub_const 1).mul (h c)).mul_const b.val
  have hr := (hq.const_add 1).sqrt r.ne'
  have hd := (hr.add_const 1).sub (h Y)
  have out := ((h Y).const_sub 2).div hd d.ne'
  convert out using 1
  · rfl
  · simp only [speed,den,rad,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
    ring

private theorem speed_zero (Y c : ℝ) (b : Radius) :
    speed 1 1 Y c b = s b * (Y*s b*(1-s b)-c/2*(1-s b^2)) := by
  have e : rad 1 1 b = 1+b.val := by unfold rad; ring
  have f : den 1 1 b = √(1+b.val) := by rw [den,e]; ring
  have h : 0 < √(1+b.val) := by have := b.property.1; positivity
  have rel := sq_sqrt (show 0 ≤ 1+b.val by have := b.property.1; positivity)
  unfold speed s
  rw [e,f]
  field_simp
  ring_nf at rel ⊢
  linear_combination (c - 2*Y) * rel

def ray (k : ℕ) (X Y : ℝ) (b : Radius) := root (exp Y) (exp (2*(X-Y)/(k-1:ℝ))) b ^ k

private def rate (k : ℕ) (Y c t : ℝ) (b : Radius) :=
  (k:ℝ) * root (exp (t*Y)) (exp (t*c)) b ^ (k-1) * speed (exp (t*Y)) (exp (t*c)) Y c b

private theorem rate_deriv (k : ℕ) (Y c t : ℝ) (ht : exp (t*Y) < 2) (b : Radius) :
    HasDerivAt (fun u => root (exp (u*Y)) (exp (u*c)) b ^ k) (rate k Y c t b) t :=
  (root_deriv Y c t ht b).pow k

private theorem rate_zero (hk : 2 ≤ k) (Y c : ℝ) (b : Radius) :
    rate k Y c 0 b = k * (Y * shift k b - c/2 * loss k b) := by
  unfold rate shift loss weight
  rw [zero_mul,zero_mul,exp_zero,root_zero,speed_zero]
  have e : s b^(k-1)*s b = s b^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  linear_combination (k:ℝ)*(Y*s b*(1-s b)-c/2*(1-s b^2))*e

private theorem rate_continuous (k : ℕ) (Y c : ℝ) {p : ℝ × Radius}
    (h : exp (p.1*Y) < 2) : ContinuousAt (fun z : ℝ × Radius => rate k Y c z.1 z.2) p := by
  have hr : 0 < rad (exp (p.1*Y)) (exp (p.1*c)) p.2 :=
    lt_of_lt_of_le one_pos (rad_ge (exp_pos _) h (exp_pos _) p.2)
  have hd : 0 < den (exp (p.1*Y)) (exp (p.1*c)) p.2 :=
    lt_of_lt_of_le (by linarith) (den_ge (exp_pos _) h (exp_pos _) p.2)
  have hb : ContinuousAt (fun z : ℝ × Radius => z.2.val) p :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hc : ContinuousAt (fun z : ℝ × Radius => rad (exp (z.1*Y)) (exp (z.1*c)) z.2) p := by
    unfold rad
    fun_prop (disch := positivity)
  have hd' : ContinuousAt (fun z : ℝ × Radius => den (exp (z.1*Y)) (exp (z.1*c)) z.2) p :=
    (hc.sqrt.add continuousAt_const).sub (by fun_prop)
  unfold rate root speed
  fun_prop (disch := positivity)

private theorem integral_rate (k : ℕ) (μ : Measure Radius) [IsProbabilityMeasure μ] (Y c : ℝ) :
    HasDerivAt (fun t => ∫ b, root (exp (t*Y)) (exp (t*c)) b ^ k ∂μ)
      (∫ b, rate k Y c 0 b ∂μ) 0 := by
  have e : ∀ᶠ t : ℝ in 𝓝 0, exp (t*Y) < 2 :=
    (show Continuous (fun t : ℝ => exp (t*Y)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp e
  let I := Metric.closedBall (0:ℝ) (δ/2)
  have hi : I ∈ 𝓝 (0:ℝ) := Metric.closedBall_mem_nhds _ (by positivity)
  have lt (t) (ht : t ∈ I) : exp (t*Y) < 2 :=
    he (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt (by linarith)))
  have hc : ContinuousOn (fun p : ℝ × Radius => rate k Y c p.1 p.2) (I ×ˢ Set.univ) :=
    fun p hp => (rate_continuous _ _ _ (lt p.1 hp.1)).continuousWithinAt
  have compact : IsCompact I := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := (compact.prod isCompact_univ).exists_bound_of_continuousOn hc
  let F := fun t b => root (exp (t*Y)) (exp (t*c)) b ^ k
  have cont (t) (ht : t ∈ I) : Continuous (F t) := by
    have hd (b : Radius) : den (exp (t*Y)) (exp (t*c)) b ≠ 0 :=
      (lt_of_lt_of_le (by linarith [lt t ht]) (den_ge (exp_pos _) (lt t ht) (exp_pos _) b)).ne'
    unfold F root
    apply Continuous.pow
    apply Continuous.div continuous_const _ hd
    unfold den rad
    fun_prop
  have h0 := mem_of_mem_nhds hi
  have cont' : Continuous (rate k Y c 0) := by
    rw [continuous_iff_continuousAt]
    intro b
    exact (rate_continuous k Y c (p := (0,b)) (lt 0 h0)).comp
      (show ContinuousAt (fun b : Radius => ((0:ℝ),b)) b by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := rate k Y c) (bound := fun _ => M) hi
    (by filter_upwards [hi] with t ht using (cont t ht).aestronglyMeasurable)
    (radius_integrable (cont 0 h0)) cont'.aestronglyMeasurable
    (ae_of_all μ fun b t ht => hM (t,b) ⟨ht,Set.mem_univ _⟩)
    (integrable_const _) (ae_of_all μ fun b t ht => rate_deriv k Y c t (lt t ht) b)).2

/-- Differentiate the actual ray integral. Compactness is used for a single
uniform derivative bound before interchanging the limit and the integral. -/
theorem integral_deriv {μ : Measure Radius} [IsProbabilityMeasure μ] (hk : 2 ≤ k) (X Y : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ b, ray k (t*X) (t*Y) b ∂μ)
      (k * (Y * drift k μ - (X-Y)/(k-1:ℝ) * deficit k μ)) 0 := by
  let c := 2*(X-Y)/(k-1:ℝ)
  have h := integral_rate k μ Y c
  have eq (t : ℝ) (b : Radius) : ray k (t*X) (t*Y) b =
      root (exp (t*Y)) (exp (t*c)) b ^ k := by
    unfold ray
    rw [show 2*(t*X-t*Y)/(k-1:ℝ) = t*c by unfold c; ring]
  simp only [eq]
  have e : rate k Y c 0 = fun b => k * (Y*shift k b - c/2*loss k b) :=
    funext (rate_zero hk Y c)
  have hs : Integrable (shift k) μ := radius_integrable (shift_cont k)
  have hl : Integrable (loss k) μ := radius_integrable (loss_cont k)
  rw [e,integral_const_mul,integral_sub (hs.const_mul _) (hl.const_mul _),integral_const_mul,
    integral_const_mul,show c/2 = (X-Y)/(k-1:ℝ) by unfold c; ring] at h
  exact h

#check integral_deriv
#print axioms integral_deriv
#check root_spec
#print axioms root_spec

end PachSelection.ApexSlope
