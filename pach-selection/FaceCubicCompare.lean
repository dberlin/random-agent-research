module

public import FaceNeedleIntegral
public import FaceNeedleAdverse

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real Set MeasureTheory Filter

variable {A B c k x : ℝ}

lemma same_crossing (hc : 0 ≤ c) (hk : 0 ≤ k) (hB : B < 1) (hx : x ∈ Ioc (0:ℝ) B) :
    0 ≤ (x-(if k = 0 then 0 else √(1-(c/k)^2)))*(c*x/√(1-x^2)-k*x) := by
  rcases hk.eq_or_lt with h|h
  · rw [ite_eq_left h.symm,← h,zero_mul,sub_zero,sub_zero]
    exact mul_nonneg hx.1.le (div_nonneg (mul_nonneg hc hx.1.le) (sqrt_nonneg _))
  rw [ite_eq_right h.ne']
  rcases le_total x (√(1-(c/k)^2)) with ht|ht
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
      (sub_nonpos.mpr (coefficient_upper h hB hx ht))
  have h₁ : 1-(c/k)^2 ≤ x^2 := (Real.sqrt_le_iff.mp ht).2
  have h₂ : √(1-x^2) ≤ c/k := Real.sqrt_le_iff.mpr ⟨div_nonneg hc hk,by linarith only [h₁]⟩
  apply mul_nonneg (sub_nonneg.mpr ht)
  rw [sub_nonneg,le_div_iff₀ (root_pos hB hx)]
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp h₂) hx.1.le]

lemma centered_affine_crossing (hc : 0 ≤ c) (hk : 0 ≤ k) (hAB : A ≤ B) (hB : B < 1) (x : ℝ) :
    0 ≤ (x-(if k = 0 then 0 else √(1-(c/k)^2)))*
      ((affine B (-k) x-affine A k x)-(density B (-c) x-density A c x)) := by
  let d := if k = 0 then 0 else √(1-(c/k)^2)
  have h (r : ℝ) (hr : r ≤ B) : 0 ≤ (x-d)*(density r c x-affine r k x) ∧
      0 ≤ (x-d)*(affine r (-k) x-density r (-c) x) := by
    by_cases hx : x ∈ Ioc (0:ℝ) r
    · simp only [density,affine,indicator_of_mem hx,neg_mul,neg_div]
      have he := same_crossing hc hk hB ⟨hx.1,hx.2.trans hr⟩
      unfold d; constructor <;> linarith only [he]
    simp [density,affine,hx]
  change 0 ≤ (x-d)*_
  linarith only [(h A hAB).1,(h B le_rfl).2]

lemma compare_third {f g : ℝ → ℝ} {a : ℝ} (hs : ∀ x, x ≤ 0 → f x = 0 ∧ g x = 0)
    (hc : ∀ x, 0 ≤ (x-a)*(g x-f x)) (ha : 0 ≤ a)
    (hf : Integrable (fun x => x*f x) volume) (hg : Integrable (fun x => x*g x) volume)
    (hf' : Integrable (fun x => x^3*f x) volume) (hg' : Integrable (fun x => x^3*g x) volume)
    (he : (∫ x, x*f x) = ∫ x, x*g x) : (∫ x, x^3*f x) ≤ ∫ x, x^3*g x := by
  have hp (x : ℝ) : a^2*(x*g x-x*f x) ≤ x^3*g x-x^3*f x := by
    rcases le_total x 0 with h|h
    · rw [(hs x h).1,(hs x h).2]; simp
    linarith only [mul_nonneg (mul_nonneg h (add_nonneg h ha)) (hc x)]
  have hh := integral_mono ((hg.sub hf).const_mul (a^2)) (hg'.sub hf') hp
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul,integral_sub hg hf,integral_sub hg' hf',he,sub_self,mul_zero] at hh
  exact sub_nonneg.mp hh

lemma whole_cubic_loss {w : ℝ → ℝ} {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hs : ∀ x, x ≤ 0 → w x = 0) (hc : ∀ x, 0 ≤ (x-a)*w x)
    (hi : Integrable (fun x => x*w x) volume) (h₀ : (∫ x, x*w x) = 0)
    (hj : Integrable (fun x => skew (u*x)*w x) volume) (hk : Integrable (fun x => x^3*w x) volume) :
    -(∫ x, skew (u*x)*w x) ≤ 4*u^3/(3*π)*(∫ x, x^3*w x) := by
  have he (g : ℝ → ℝ) : (∫ x in Ioi (0:ℝ), g x*w x) = ∫ x, g x*w x := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,hs x (le_of_not_gt hx),mul_zero]
  have hm : (∫ x in Ioi (0:ℝ), x*w x) = 0 := (he (fun x => x)).trans h₀
  have hh := cubic_loss ha hu (ae_restrict_mem measurableSet_Ioi) (.of_forall hc) hi.restrict hm hj.restrict hk.restrict
  rw [he (fun x => skew (u*x)),he (fun x => x^3)] at hh
  exact hh

end PachSelection.Orthant.Needle
