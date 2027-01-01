module

public import FaceSignArc
public import FaceNeedleBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real

def arcGap (t : ℝ) := sin t*(1+cos t)-2*t*cos t

lemma arcGap_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) : 0 ≤ arcGap t := by
  have hh : arcGap 0 ≤ arcGap t := by
    apply endpoint_comparison ht
    intro x hx
    have hd : HasDerivAt arcGap (cos x*(1+cos x)+sin x*(-sin x)-(2*cos x+2*x*(-sin x))) x := by
      convert ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).const_add 1)).sub
        (((hasDerivAt_id' x).const_mul 2).mul (hasDerivAt_cos x)) using 1
      · rfl
      ring
    have h₀ : 0 ≤ x := hx.1
    have hπ : x ≤ π := by linarith only [hx.2,ht',pi_pos]
    exact ⟨_,by linarith only [sin_sq_add_cos_sq x,cos_le_one x,
      mul_le_mul_of_nonneg_right (Real.sin_le h₀) (sin_nonneg_of_nonneg_of_le_pi h₀ hπ)],hd⟩
  simpa [arcGap] using hh

lemma arc_remainder_pos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    arcsin x-x ≤ (π/2-1)*x^2 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  let f := fun t => (t-sin t)/(sin t)^2
  have h₁ := arcsin_pos.mpr h
  have h₂ := arcsin_le_pi_div_two x
  have hh : f (arcsin x) ≤ f (π/2) := by
    apply endpoint_comparison h₂
    intro t ht
    have hp : 0 < t := h₁.trans_le ht.1
    have hu' : t ≤ π/2 := ht.2
    have hs := sin_pos_of_pos_of_lt_pi hp (by linarith only [hu',pi_pos])
    have hd := ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).div ((hasDerivAt_sin t).pow 2)
      (pow_ne_zero 2 hs.ne')
    refine ⟨_,?_,hd⟩
    apply div_nonneg _ (sq_nonneg _)
    norm_num
    linarith only [show 0 ≤ sin t*(sin t*(1+cos t)-2*t*cos t) from
      mul_nonneg hs.le (arcGap_nonneg hp.le hu')]
  unfold f at hh
  rw [sin_arcsin (by linarith only [hx]) hu,sin_pi_div_two,one_pow,div_one] at hh
  exact (div_le_iff₀ (pow_pos h 2)).mp hh

lemma arc_remainder {x : ℝ} (hx : -1 ≤ x) (hu : x ≤ 1) :
    |arcsin x-x| ≤ (π/2-1)*x^2 := by
  have hpos (y : ℝ) (h : 0 ≤ y) (h' : y ≤ 1) : |arcsin y-y| ≤ (π/2-1)*y^2 := by
    have hs := Real.sin_le (arcsin_nonneg.mpr h)
    rw [sin_arcsin (by linarith only [h]) h'] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    exact arc_remainder_pos h h'
  rcases le_total 0 x with h|h
  · exact hpos _ h hu
  have he := hpos (-x) (neg_nonneg.mpr h) (by linarith only [hx])
  rw [arcsin_neg,neg_sub_neg,abs_sub_comm,neg_sq] at he
  exact he

end PachSelection.Orthant.Needle
