module

public import FaceFGProfileIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter MeasureTheory Real

lemma tent_chord {a b : ℝ} {f : ℝ → ℝ} (hs : ConcaveOn ℝ (Icc a b) f)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x ≤ y)
    (hi : IntervalIntegrable f volume x y) :
    (y-x)*(f x+f y) ≤ 2*(∫ t in x..y, f t) := by
  rcases h.eq_or_lt with he|he
  · subst y; simp
  have hp := sub_pos.mpr he
  have hd : IntervalIntegrable (fun t => f (x+y-t)) volume x y := by
    simpa only [add_sub_cancel_left,add_sub_cancel_right] using hi.symm.comp_sub_left (x+y)
  have hm (t) (ht : t ∈ Icc x y) : f x+f y ≤ f t+f (x+y-t) := by
    let u := (y-t)/(y-x)
    let v := (t-x)/(y-x)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) hp.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hp.le
    have huv : u+v = 1 := by unfold u v; rw [← add_div]; field_simp; ring
    have h₁ := hs.2 hx hy hu hv huv
    have h₂ := hs.2 hx hy hv hu (by rw [add_comm,huv])
    have ht₁ : u*x+v*y = t := by unfold u v; field_simp; ring
    have ht₂ : v*x+u*y = x+y-t := by unfold u v; field_simp; ring
    simp only [smul_eq_mul,ht₁,ht₂] at h₁ h₂
    linarith only [h₁,h₂,congrArg (· * (f x+f y)) huv]
  have ht := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := f x+f y)) (hi.add hd) hm
  change (∫ _ in x..y, f x+f y) ≤ ∫ t in x..y, f t+f (x+y-t) at ht
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add hi hd,
    intervalIntegral.integral_comp_sub_left,add_sub_cancel_right,add_sub_cancel_left] at ht
  linarith only [ht]

lemma tent_height {a b : ℝ} {f : ℝ → ℝ} (hs : ConcaveOn ℝ (Icc a b) f)
    (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x) (x : ℝ) (hx : x ∈ Icc a b) :
    (b-a)*f x ≤ 2*(∫ t in a..b, f t) := by
  have hab := hx.1.trans hx.2
  have ht (u v : ℝ) : IntervalIntegrable f volume u v := ⟨hi.integrableOn,hi.integrableOn⟩
  have hl := tent_chord hs (left_mem_Icc.mpr hab) hx hx.1 (ht a x)
  have hr := tent_chord hs hx (right_mem_Icc.mpr hab) hx.2 (ht x b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (ht a x) (ht x b)]
  linarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hx.1) (hn a),mul_nonneg (sub_nonneg.mpr hx.2) (hn b)]

end PachSelection.Orthant.NeedleSelection
