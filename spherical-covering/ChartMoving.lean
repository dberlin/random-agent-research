module

public import ChartExitGrid

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMoving
open Real Set ChartConcentration ChartExitGrid ChartExitTail SignedTangent

/-! The reference may move with the cap parameter. The price floor and
secant test below do not divide by the distance to that reference. -/
variable {n : ℕ} {r c t x : ℝ}

lemma exp_floor (x : ℝ) : x^2/(2+max (-x) 0) ≤ exp x-1-x := by
  rcases le_total 0 x with hx|hx
  · have h : exp 0-0-(0:ℝ)^2/2 ≤ exp x-x-x^2/2 := by
      apply rise (g := fun z => exp z-z-z^2/2) hx
      intro z _
      refine ⟨_,((Real.hasDerivAt_exp z).sub (hasDerivAt_id' z)).sub
        (((hasDerivAt_id' z).pow 2).div_const 2),?_⟩
      norm_num
      linarith only [add_one_le_exp z]
    rw [max_eq_right (neg_nonpos.mpr hx)]
    rw [exp_zero] at h
    linarith only [h]
  · have h : 2+x-exp x*(2-x) ≤ 2+0-exp 0*(2-0) := by
      apply rise (g := fun z => 2+z-exp z*(2-z)) hx
      intro z _
      refine ⟨_,((hasDerivAt_id' z).const_add 2).sub
        ((Real.hasDerivAt_exp z).mul ((hasDerivAt_id' z).const_sub 2)),?_⟩
      have hz := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
      rw [← exp_add,neg_add_cancel,exp_zero] at hz
      linarith only [hz]
    rw [exp_zero] at h
    rw [max_eq_left (neg_nonneg.mpr hx),div_le_iff₀ (by linarith : 0 < 2 + -x)]
    linarith only [h]

private def score (n : ℕ) (c : ℝ) := -log (q n (n-1) (√(n:ℝ)*c))

private lemma derivative (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    0 < exitH (n-1) c-c ∧ HasDerivAt (score n) (rate n c/(exitH (n-1) c-c)) c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm : 2 < (n:ℝ)-1 := by
    have : 3 < (n:ℝ) := by exact_mod_cast hn
    linarith
  have hs := sqrt_pos.mpr hp
  have hq := q_pos hp hm (band_cos hp hc)
  have hA := A_pos hp hm (band_cos hp hc)
  have e : A n (n-1) (√(n:ℝ)*c) =
      √(n:ℝ)*(exitH (n-1) c-c)*q n (n-1) (√(n:ℝ)*c) := by
    rw [mul_sub,← H_cos hn hc,sub_mul,H,div_mul_cancel₀ _ hq.ne',A]
  rw [e] at hA
  have hg := pos_of_mul_pos_right (pos_of_mul_pos_left hA hq.le) hs.le
  refine ⟨hg,?_⟩
  have hd := (q_deriv n (√(n:ℝ)*c) hm).comp c ((hasDerivAt_id' c).const_mul (√(n:ℝ)))
  refine (hd.log hq.ne').neg.congr_deriv ?_
  simp only [Function.comp_apply,mul_one,rate,speed,e]
  field_simp

private lemma log_support (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    exp ((exitH (n-1) c-exitH (n-1) t)/(exitH (n-1) t-t)) ≤ exitPsi n c/exitPsi n t := by
  let g := exitH (n-1) t-t
  let F := fun z => score n z-exitH (n-1) z/g
  have hg : 0 < g := (derivative hn ht).1
  have hd (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :=
    (derivative hn hz).2.sub ((mean_deriv hn hz).div_const g)
  have hgap := gap_anti (show 2 < n-1 by omega)
  have hs : F t ≤ F c := by
    rcases le_total t c with h|h
    · apply rise h
      intro z hz
      have hi : z ∈ Ioo (-1:ℝ) 1 := ⟨ht.1.trans_le hz.1,hz.2.trans_lt hc.2⟩
      exact ⟨_,hd z hi,sub_nonneg.mpr (div_le_div_of_nonneg_left (rate_pos hn hi).le
        (derivative hn hi).1 (hgap ht hi hz.1))⟩
    · apply neg_le_neg_iff.mp
      apply rise (g := fun z => -F z) h
      intro z hz
      have hi : z ∈ Ioo (-1:ℝ) 1 := ⟨hc.1.trans_le hz.1,hz.2.trans_lt ht.2⟩
      exact ⟨_,(hd z hi).neg,neg_nonneg.mpr (sub_nonpos.mpr
        (div_le_div_of_nonneg_left (rate_pos hn hi).le hg (hgap hi ht hz.2)))⟩
  have hp : 0 < (n:ℝ) := by positivity
  have hm : 2 < (n:ℝ)-1 := by
    have : 3 < (n:ℝ) := by exact_mod_cast hn
    linarith
  have hqt := q_pos hp hm (band_cos hp ht)
  have hqc := q_pos hp hm (band_cos hp hc)
  have htot : q n (n-1) (√(n:ℝ)*(-1)) ≠ 0 := by
    intro e
    have h := psi_cos hn hc
    rw [e,zero_div] at h
    exact (psi_pos n hc.2).ne h
  rw [← psi_cos hn hc,← psi_cos hn ht,div_div_div_cancel_left₀ _ _ htot]
  apply (le_log_iff_exp_le (div_pos hqt hqc)).mp
  rw [log_div hqt.ne' hqc.ne',sub_div]
  unfold F score g at hs
  linarith only [hs]

variable (h : Initial n r)

def drift (c : ℝ) := (exitH (n-1) c-h.ref.h)/(h.ref.h-h.t)

theorem price (hc : c ∈ Ioo (-1:ℝ) 1) : exp (drift h c)-1-drift h c ≤ exitP h.ref c := by
  rw [price_eq]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_pos h.ref.Cpos h.ref.hpos).le
    (ell_tangent h.dim (ref_mem h) hc))
  rw [one_div,inv_mul_eq_div]
  exact sub_le_sub (sub_le_sub (log_support h.dim (ref_mem h) hc) le_rfl) le_rfl

/-- A single nonnegative lower endpoint suffices to the right. -/
theorem right (hc : c ∈ Ioo (-1:ℝ) 1) (hx : 0 ≤ x) (hb : x ≤ drift h c) :
    exp x-1-x ≤ exitP h.ref c := by
  refine le_trans ?_ (price h hc)
  apply rise (g := fun z => exp z-1-z) hb
  intro z hz
  exact ⟨_,((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id' z),
    sub_nonneg.mpr (one_le_exp (hx.trans hz.1))⟩

theorem left (hc : c ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Ioo (-1:ℝ) 1) (hl : c ≤ x) :
    h.ref.C*(h.ref.h*exitEll n x-h.ref.l*exitH (n-1) x)-1 ≤ exitP h.ref c := by
  have h₁ := mul_le_mul_of_nonneg_left (ell_anti h.dim hc hx hl) h.ref.hpos.le
  have h₂ := mul_le_mul_of_nonneg_left (H_mono (by have := h.dim; omega : 2 < n-1) hc hx hl) h.ref.lpos.le
  unfold exitP
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂) h.ref.Cpos.le,
    div_pos (psi_pos n hc.2) h.ref.ψpos]

/-- No loss or division by zero at a coinciding exit and reference. -/
theorem distance (hc : c ∈ Ioo (-1:ℝ) 1) :
    let g := h.ref.h-h.t
    (exitH (n-1) c-h.ref.h)^2 ≤ g*(2*g+max (h.ref.h-exitH (n-1) c) 0)*exitP h.ref c := by
  let g := h.ref.h-h.t
  have hg : 0 < g := (derivative h.dim (ref_mem h)).1
  have he := (exp_floor (drift h c)).trans (price h hc)
  have hp : 0 < 2+max (-drift h c) 0 := by linarith [le_max_right (-drift h c) 0]
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp he) (sq_nonneg g)
  have hz : max (-drift h c) 0 * g = max (h.ref.h-exitH (n-1) c) 0 := by
    rw [max_mul_of_nonneg _ _ hg.le,zero_mul,neg_mul,drift,div_mul_cancel₀ _ hg.ne',neg_sub]
  rw [drift,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hg.ne')] at hx
  dsimp only
  unfold drift at hz
  unfold g at hz hx
  linarith only [hx,congrArg (fun z => z*(h.ref.h-h.t)*exitP h.ref c) hz]

theorem block {F : ℝ → ℝ} {v D : ℝ} {I J : Set ℝ} (d : Derivs n F J (-v) v)
    (hi : J ⊆ Ioo (-1:ℝ) 1) (hI : ∀ c ∈ I, uIcc h.t c ⊆ J)
    (hv : ∀ c ∈ I, let g := h.ref.h-h.t
                   v^2*(g*(2*g+max (h.ref.h-exitH (n-1) c) 0)) ≤ D^2) :
    Block h.ref (fun c => F c-F h.t) D I := by
  intro c hc
  have hc' := hi (hI c hc (right_mem_uIcc))
  refine (d.square h.dim hi (hI c hc)).trans ((mul_le_mul_of_nonneg_left (distance h hc')
    (sq_nonneg v)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv c hc) (price_nonneg h hc')

/-! ## Southern half of the mesh -/

open ChartIdent

/-- Integrating the derivative of `sin^m * cos` gives the comparison
directly: the boundary term is nonpositive on the southern half. -/
lemma south_mass {m : ℕ} (hm : 0 < m) (hc : c ∈ Ioc (-1:ℝ) 0) :
    (m:ℝ)*exitI m c ≤ (m+1:ℝ)*exitI (m+1) c := by
  have hd (v : ℝ) : HasDerivAt (fun u => sin u^m*cos u)
      ((m:ℝ)*sin v^(m-1)-(m+1:ℝ)*sin v^(m+1)) v := by
    refine (((hasDerivAt_sin v).fun_pow m).mul (hasDerivAt_cos v)).congr_deriv ?_
    have he : sin v ^ (m-1) * sin v = sin v ^ m := by
      rw [← pow_succ,Nat.sub_add_cancel hm]
    rw [pow_succ,← he]
    nlinarith only [congrArg (fun z => (m:ℝ)*sin v^(m-1)*z) (sin_sq_add_cos_sq v)]
  have hi (j : ℕ) : IntervalIntegrable (fun v => sin v^j) MeasureTheory.volume 0 (arccos c) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he : (m:ℝ)*exitI m c-(m+1:ℝ)*exitI (m+2) c = sin (arccos c)^m*c := by
    unfold exitI
    rw [show m+2-1 = m+1 by omega,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
        ((hi _).const_mul _) ((hi _).const_mul _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [cos_arccos hc.1.le (hc.2.trans zero_le_one),hm.ne']
  have hs := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg c) (arccos_le_pi c)
  apply le_trans (sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg hs _) hc.2)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold exitI
  rw [show m+2-1 = m+1 by omega,Nat.add_sub_cancel]
  apply intervalIntegral.integral_mono_on (arccos_nonneg c) (hi _) (hi _)
  intro v hv
  rw [pow_succ]
  exact mul_le_of_le_one_right
    (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans (arccos_le_pi c))) _) (sin_le_one v)

theorem south (hn : 3 < n) (hc : c ∈ Ioc (-1:ℝ) 0) :
    exitL n c ∈ Icc (0:ℝ) ((exitH (n-1) c-c)/√(1-c^2)) ∧
    kappaTwo n c ∈ Icc (0:ℝ) (1/(n:ℝ)) := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1,hc.2.trans_lt zero_lt_one⟩
  have hd : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  have hs := sqrt_pos.mpr hd
  have hH := Ray.H_pos (by omega : 2 < n) hi
  have hh := Ray.H_pos (by omega : 2 < n-1) hi
  have hg := sub_pos.mpr (hc.2.trans_lt hh)
  have hmul : exitH n c ≤ √(1-c^2)*exitH (n-1) c := by
    have he := south_mass (by omega : 0 < n-1) hc
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),← Nat.cast_succ,
      show (n-1).succ = n by omega] at he
    have hm : 0 < ((n-1:ℕ):ℝ)*exitI (n-1) c :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (exitI_pos _ hi.2)
    rw [exitH,exitH,← mul_div_assoc,← sin_arccos,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact div_le_div_of_nonneg_left (pow_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg c) (arccos_le_pi c)) _) hm he
  constructor
  · rw [exitL,excess]
    refine ⟨by positivity, (div_le_iff₀ hh).mpr ?_⟩
    apply (mul_le_mul_of_nonneg_right hmul (div_nonneg hg.le hd.le)).trans
    apply le_of_eq
    field_simp
    exact sq_sqrt hd.le
  · have hp : 0 < (n:ℝ) := by positivity
    have hb := slope_nonneg (by exact_mod_cast hn : (3:ℝ) < n) (band_cos hp hi)
    rw [slope_cos hn hi,exitSlope] at hb
    rw [le_div_iff₀ (mul_pos hH hg),zero_mul] at hb
    exact ⟨hb,
      sub_le_self _ (mul_nonneg hH.le ((by positivity : 0 ≤ (n:ℝ)⁻¹).trans (ell_lower hn hi)))⟩

end SphericalCovering.ChartMoving
