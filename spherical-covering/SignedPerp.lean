module

public import SignedTangent

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedPerp

open Real Set MeasureTheory SignedTangent

variable {p s P x y t : ℝ}

def norm (p : ℝ) := q 1 (p-1) (-1)
def dens (p x : ℝ) := f 1 (p-1) x / norm p
def cutoff (s x : ℝ) := min 1 (s / √(1-x^2))
def conditional (p s x : ℝ) := 2 * (q 1 (p-2) (cutoff s x) / norm (p-1))
def cost (p s : ℝ) := s * (f 1 (p-2) s / norm (p-1)) / (p-3)
def score (p x : ℝ) := 1 - (p-3)*x^2/(1-x^2)
def flux (p x : ℝ) := (f 1 (p-1) x - (p-3)*x^2*f 1 (p-3) x) / norm p

lemma norm_pos (hp : 3 < p) : 0 < norm p := by
  unfold norm q
  rw [sqrt_one]
  apply intervalIntegral.integral_pos (by norm_num) (f_cont 1 (by linarith)).continuousOn
  · intro z hz
    have : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
    exact rpow_nonneg this _
  exact ⟨0, by norm_num, f_pos zero_lt_one (by norm_num [band])⟩

private lemma pos (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1 - x^2 := by nlinarith [hx.1,hx.2]

private lemma mem (hx : x ∈ Ico (0:ℝ) 1) : x ∈ band 1 := by
  rw [band,sqrt_one]; exact ⟨by linarith [hx.1],hx.2⟩

lemma cost_nonneg (hp : 5 < p) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ cost p s :=
  (div_pos (mul_pos hs.1 (div_pos (f_pos zero_lt_one (mem ⟨hs.1.le,hs.2⟩))
    (norm_pos (by linarith)))) (by linarith)).le

private lemma root_inv (hx : x ∈ Ico (0:ℝ) 1) : 1 ≤ (√(1-x^2))⁻¹ := by
  rw [one_le_inv₀ (sqrt_pos.mpr (pos hx))]
  exact sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

/-- The secant of the square root at arguments ≥ 1 is at most 1/2.
Clipping at the endpoint can only decrease the change in the cutoff. -/
private lemma cutoff_bounds (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≤ y) :
    s ≤ cutoff s x ∧ cutoff s x ≤ cutoff s y ∧ cutoff s y ≤ 1 ∧
    2*(cutoff s y - cutoff s x) ≤ s*(y^2/(1-y^2) - x^2/(1-x^2)) := by
  let a := (√(1-x^2))⁻¹
  let b := (√(1-y^2))⁻¹
  have ha : 1 ≤ a := root_inv hx
  have hb : 1 ≤ b := root_inv hy
  have hab : a ≤ b := by
    unfold a b
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (sqrt_pos.mpr (pos hy)) (sqrt_le_sqrt (by nlinarith [hx.1]))
  have hst : s*a ≤ s*b := mul_le_mul_of_nonneg_left hab hs.1.le
  simp only [cutoff,div_eq_mul_inv]
  refine ⟨le_min hs.2.le (le_mul_of_one_le_right hs.1.le ha), min_le_min le_rfl hst,
    min_le_left _ _, ?_⟩
  have hc : min 1 (s*b) - min 1 (s*a) ≤ s*b - s*a := by
    rw [sub_le_iff_le_add, add_min]
    exact le_min (by linarith [min_le_left 1 (s*b)]) (by linarith [min_le_right 1 (s*b)])
  have hsq (z : ℝ) (h : z ∈ Ico (0:ℝ) 1) :
      z^2*(1-z^2)⁻¹ = ((√(1-z^2))⁻¹)^2 - 1 := by
    rw [inv_pow, sq_sqrt (pos h).le]
    have := pos h
    field_simp
    ring
  rw [hsq x hx,hsq y hy]
  have he : 2*(b-a) ≤ b^2-a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a-2 by linarith)]
  change 2*(min 1 (s*b) - min 1 (s*a)) ≤ s*((b^2-1)-(a^2-1))
  linarith only [hc, mul_le_mul_of_nonneg_left he hs.1.le]

theorem corrected_mono (hp : 5 < p) (hs : s ∈ Ioo (0:ℝ) 1) :
    MonotoneOn (fun x => conditional p s x - cost p s * score p x) (Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hsx,hxy',hy',hd⟩ := cutoff_bounds hs hx hy hxy
  have hcont := f_cont 1 (show 2 < p-2 by linarith)
  have hi : q 1 (p-2) (cutoff s x) - q 1 (p-2) (cutoff s y) ≤
      (cutoff s y - cutoff s x)*f 1 (p-2) s := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (cutoff s x) (cutoff s y)) (hcont.intervalIntegrable _ (√1))
    rw [q,q,← h,add_sub_cancel_right]
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hxy' (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro z hz
    have hl := hsx.trans hz.1
    have hu := hz.2.trans hy'
    exact rpow_le_rpow (by unfold rad; nlinarith [hs.1])
      (by unfold rad; nlinarith [hs.1]) (by linarith)
  have hf : 0 ≤ f 1 (p-2) s := (f_pos zero_lt_one (mem ⟨hs.1.le,hs.2⟩)).le
  have hz : 0 < norm (p-1) := norm_pos (by linarith)
  have hc : cost p s * (p-3) = s * (f 1 (p-2) s / norm (p-1)) :=
    div_mul_cancel₀ _ (by linarith)
  have hh := div_le_div_of_nonneg_right (show 2*(q 1 (p-2) (cutoff s x)-q 1 (p-2) (cutoff s y)) ≤
      s*(y^2/(1-y^2)-x^2/(1-x^2))*f 1 (p-2) s by
        linarith only [hi, mul_le_mul_of_nonneg_right hd hf]) hz.le
  simp only [conditional,score, mul_sub, mul_one, ← mul_div_assoc, ← mul_assoc, hc]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

lemma flux_eq (hx : x ∈ Ico (0:ℝ) 1) : flux p x = score p x * dens p x := by
  have hf : f 1 (p-3) x = f 1 (p-1) x / (1-x^2) := by
    unfold f
    rw [show (p-3-2)/2 = (p-1-2)/2-1 by ring, rpow_sub_one (rad_pos zero_lt_one (mem hx)).ne']
    rfl
  rw [flux,hf,dens,score]; ring

private lemma flux_cont (hp : 5 < p) : Continuous (flux p) :=
  ((f_cont 1 (by linarith)).sub ((continuous_const.mul (continuous_id'.pow 2)).mul
    (f_cont 1 (by linarith)))).div_const _

theorem flux_tail (hp : 5 < p) (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ x in Ioo t 1, flux p x) = -t*dens p t := by
  have hc : Continuous (dens p) := (f_cont 1 (by linarith)).div_const _
  have hi := flux_cont hp
  have hd (x) (hx : x ∈ Ioo t 1) : HasDerivAt (fun z => z * dens p z) (flux p x) x := by
    have h : x ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hx.1.le,hx.2⟩
    rw [flux_eq h]
    refine ((hasDerivAt_id' x).mul ((f_deriv zero_lt_one (mem h) (p-1)).div_const (norm p))).congr_deriv ?_
    rw [score,dens,rad]; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
      (continuous_id'.mul hc).continuousOn hd (hi.intervalIntegrable _ _)]
  have h1 : dens p 1 = 0 := by
    simp [dens,f,rad,zero_rpow (show (p-1-2)/2 ≠ 0 by linarith)]
  simp only [Pi.mul_apply,h1]; ring

/-- A monotone correction with zero total mass has nonnegative mass in
every upper interval. This avoids differentiating at the clipped endpoint. -/
private theorem upper_nonneg {g w u : ℝ → ℝ} (hg : MonotoneOn g (Ico 0 1))
    (hw : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ w x) (hu : ∀ x ∈ Ioo (0:ℝ) 1, u x = (g x - P)*w x)
    (hi : IntegrableOn u (Ioo 0 1)) (he : (∫ x in Ioo 0 1, u x) = 0)
    (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ ∫ x in Ioo t 1, u x := by
  have ht' := Ioo_subset_Ico_self ht
  rcases le_total P (g t) with h|h
  · apply setIntegral_nonneg measurableSet_Ioo
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hx.1,hx.2⟩
    rw [hu _ hx']
    exact mul_nonneg (sub_nonneg.mpr (h.trans (hg ht' (Ioo_subset_Ico_self hx') hx.1.le))) (hw _ hx')
  have hl : (∫ x in Ioo 0 t, u x) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioo
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    rw [hu _ hx']
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((hg (Ioo_subset_Ico_self hx') ht' hx.2.le).trans h)) (hw _ hx')
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have h1 : IntervalIntegrable u volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_right ht.2.le))
  have h2 : IntervalIntegrable u volume t 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_left ht.1.le))
  have e := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_of_le zero_le_one] at e
  simp only [integral_Ioc_eq_integral_Ioo] at e
  linarith only [e,he,hl]

theorem lower (hp : 5 < p) (hs : s ∈ Ioo (0:ℝ) 1) (hP : 0 < P)
    (hzero : (∫ x in Ioo 0 1, conditional p s x * dens p x) = P/2)
    (hm : (∫ x in Ioo 0 1, dens p x) = 1/2)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    -cost p s * t * dens p t ≤ (∫ x in Ioo t 1, conditional p s x * dens p x) -
      P * ∫ x in Ioo t 1, dens p x := by
  let u := fun x => conditional p s x * dens p x - P * dens p x - cost p s * flux p x
  have hi : IntegrableOn (fun x => conditional p s x * dens p x) (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (hzero.trans_ne (by positivity))
  have hj : IntegrableOn (dens p) (Ioo 0 1) := Integrable.of_integral_ne_zero (hm.trans_ne (by norm_num))
  have hk : IntegrableOn (flux p) (Ioo 0 1) :=
    ((flux_cont hp).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hu : IntegrableOn u (Ioo 0 1) := (hi.sub (hj.const_mul P)).sub (hk.const_mul _)
  have eq (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) : (∫ x in Ioo z 1, u x) =
      (∫ x in Ioo z 1, conditional p s x * dens p x) - P * (∫ x in Ioo z 1, dens p x) -
        cost p s * (-z * dens p z) := by
    have hsub : Ioo z 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hz.1 le_rfl
    unfold u
    have hl : IntegrableOn (fun x => conditional p s x * dens p x - P * dens p x) (Ioo z 1) :=
      (hi.mono_set hsub).sub ((hj.mono_set hsub).const_mul P)
    rw [integral_sub hl ((hk.mono_set hsub).const_mul (cost p s)),
      integral_sub (hi.mono_set hsub) ((hj.mono_set hsub).const_mul P),
      integral_const_mul, integral_const_mul, flux_tail hp hz]
  have h0 : (∫ x in Ioo 0 1, u x) = 0 := by
    rw [eq 0 ⟨le_rfl,zero_lt_one⟩,hzero,hm]; ring
  have he := upper_nonneg (P := P) (corrected_mono hp hs) (w := dens p)
    (fun _ hx => div_nonneg (f_pos zero_lt_one (mem (Ioo_subset_Ico_self hx))).le
      (norm_pos (by linarith)).le) (by
        intro x hx
        dsimp only [u]
        rw [flux_eq (Ioo_subset_Ico_self hx)]
        ring) hu h0 ht
  rw [eq t (Ioo_subset_Ico_self ht)] at he
  linarith only [he]

end SphericalCovering.SignedPerp
