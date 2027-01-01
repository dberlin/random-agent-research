module

public import FaceNeedleIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Set Real MeasureTheory

lemma scaled_area {B c : ℝ} (hB : 0 < B) (hb : B < 1) (he : c*B ≤ √(1-B^2)) :
    B ≤ 2*(∫ x, density B (-c) x) := by
  let v := √(1-B^2)
  have hv : 0 < v := root_positive hb ⟨hB.le,le_rfl⟩
  have hv' : v ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [sq_nonneg B]⟩
  have he' : 2*(c*B) ≤ 1+v := by change c*B ≤ v at he; linarith only [he,hv']
  have hsq : v^2 = 1-B^2 := Real.sq_sqrt (Real.sqrt_pos.mp hv).le
  have h := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hv')
  rw [density_area hb hB.le]
  change B ≤ 2*(B + -c*(1-v))
  apply le_of_mul_le_mul_left _ hB
  linarith only [h,hsq]

lemma negative_envelope {A B c : ℝ} (hA : 0 ≤ A) (ha : A < 1) (hB : 0 < B) (hb : B < 1)
    (hc : 0 ≤ c) (he : c*B ≤ √(1-B^2)) (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    2*c*(∫ x, density B (-c) x) ≤ √(1-A^2) := by
  let v := √(1-B^2)
  have hv : 0 < v := root_positive hb ⟨hB.le,le_rfl⟩
  have hv' : v ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [sq_nonneg B]⟩
  have hsq : v^2 = 1-B^2 := Real.sq_sqrt (Real.sqrt_pos.mp hv).le
  have ha' : v^2+(1-v^2)*2*(c*B)/3 ≤ 1-A^2 := by
    rw [hsq]
    linarith only [support_bound hc hA ha hB.le hb hm]
  refine le_trans ?_ (root_bound (mul_nonneg hc hB.le) he hv' ha')
  rw [density_area hb hB.le]
  change 2*c*(B + -c*(1-v)) ≤ 2*(c*B)-2*(c*B)^2/(1+v)
  have hp : 0 < 1+v := by positivity
  field_simp
  linarith only [congrArg (fun z => c^2*z) hsq]

/-- For the transformed adverse needle no comparison model, root test,
monotonicity or integrability assumptions remain. -/
theorem adverse {A B c u : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hb : B < 1)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (he : c*B ≤ √(1-B^2))
    (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    4/9*((∫ x, density B (-c) x)+(∫ x, density A c x)) ≤
      1/2*((∫ x, density B (-c) x)+(∫ x, density A c x)) +
        ∫ x, skew (u*x)*(density B (-c) x-density A c x) := by
  let L := ∫ x, density B (-c) x
  let k := 1/(2*L)
  have hB := hA.trans_le hAB
  have ha := hAB.trans_lt hb
  have hL := scaled_area hB hb he
  have hp : 0 < L := by unfold L; linarith only [hL,hB]
  have hk : 0 < k := by unfold k; positivity
  have h₁ : B ≤ 1/k := by unfold k; rw [one_div_one_div]; exact hL
  have h₂ : c/k ≤ √(1-A^2) := by
    have hn := negative_envelope hA.le ha hB hb hc he hm
    change 2*c*L ≤ _ at hn
    unfold k; rw [one_div,div_inv_eq_mul]; linarith only [hn]
  have hf := density_integrable hb (-c)
  have hg := density_integrable ha c
  have hs : Sides volume (density B (-c)) (density A c) := ⟨hf.1,hg.1,hf.2,hg.2,hm⟩
  have hi : Integrable (fun x => skew (u*x)*(density B (-c) x-density A c x)) volume := by
    have hcont : Continuous (fun x => skew (u*x)) := by
      have h (x : ℝ) : 1+(u*x)^2 ≠ 0 := by positivity
      unfold skew; fun_prop (disch := exact h)
    have hbound (x : ℝ) : ‖skew (u*x)‖ ≤ 1/2 := by
      rw [Real.norm_eq_abs,abs_le]
      have ht := skew_le_half (-(u*x))
      rw [skew_odd] at ht
      exact ⟨by linarith only [ht],skew_le_half _⟩
    exact (hf.1.sub hg.1).bdd_mul hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  apply model_four_ninths hs hk (Filter.Eventually.of_forall (positive_crossing hc hk hb h₁))
    (Filter.Eventually.of_forall (negative_crossing hk hc ha h₂)) _ hu hA
    (Filter.Eventually.of_forall (reflection_crossing hc hAB hb he)) hi
  change L = 1/(2*k)
  unfold k; field_simp

end PachSelection.Orthant.Needle
