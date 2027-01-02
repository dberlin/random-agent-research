module

public import SignedPerpLaw
public import SignedPerp

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedUnit

open MeasureTheory Module ProbabilityTheory Real Set SignedPair SignedPerpLaw SignedTangent
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {p : ℕ} {P s : ℝ}

def error (p s t : ℝ) := if t ∈ Ioo (0:ℝ) 1 then SignedPerp.cost p s * t * dens p t else 0

def intensity (n : ℕ) (d t h a P l r s : ℝ) :=
  SignedPair.integrand d t h a P l r (tail (n-1:ℝ)) (error (n-1:ℝ) s)

lemma error_nonneg (hp : 5 < (p:ℝ)) (hs : s ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    0 ≤ error p s t := by
  unfold error
  split
  · rename_i ht
    have h : t ∈ band 1 := by rw [band,sqrt_one]; exact ⟨by linarith [ht.1],ht.2⟩
    exact mul_nonneg (mul_nonneg (SignedPerp.cost_nonneg hp hs) ht.1.le)
      (div_nonneg (f_pos zero_lt_one h).le (normalizer (by linarith)).le)
  exact le_rfl

lemma tail_integral (hd : finrank ℝ F = p) (hp : 3 < (p:ℝ)) {b : F} (hb : ‖b‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) : tail p t = ∫ x in Ioo t 1, dens p x := by
  have h := zonal_restrict hd hp hb ht (fun _ => 1)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul,zonal_tail_unit hd hp hb] using h

theorem quantile (hd : finrank ℝ F = p) (hp : 3 < (p:ℝ)) {b : F} (hb : ‖b‖ = 1)
    (hP : P ∈ Ioo (0:ℝ) 1) : ∃ s ∈ Ioo (0:ℝ) 1, 2 * tail p s = P := by
  have h₀ : 2 * tail p 0 = 1 := by
    rw [tail_integral hd hp hb le_rfl, half_mass hd hp hb]; norm_num
  have h₁ : 2 * tail p 1 = 0 := by rw [tail_integral hd hp hb zero_le_one]; simp
  have hcont : Continuous (fun t => 2 * tail p t) := by
    unfold tail
    exact continuous_const.mul (((q_cont 1 (by linarith)).comp
      (continuous_const.min (continuous_const.max continuous_id'))).div_const _)
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show P ∈ Icc (2 * tail p 1) (2 * tail p 0) by rw [h₀,h₁]; exact Ioo_subset_Icc_self hP)
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,e⟩
  · rintro rfl; exact hP.2.ne (e.symm.trans h₀)
  · rintro rfl; exact hP.1.ne (h₁.symm.trans e)

theorem zonal (hd : finrank ℝ F = p) (hp : 5 < (p:ℝ)) (hs : s ∈ Ioo (0:ℝ) 1)
    (hP : 0 < P) (he : 2 * tail p s = P) : Zonal F s P (tail p) (error p s) := by
  have hp' : 3 < (p:ℝ) := by linarith
  have hside (c : F) (hc : ‖c‖ = 1) : (stdGaussian F).real (side c s) = P :=
    (side_eq hd hp' hc hs.1).trans he
  refine ⟨hside,fun _ hb => cap_eq hd hp' hb,error_nonneg hp hs,?_⟩
  intro b c hb hc ho t ht
  have hp₄ : 4 < (p:ℝ) := by linarith
  rw [perp hd hp₄ hb hc ho hs.1 ht.le,tail_integral hd hp' hb ht.le]
  by_cases ht' : t < 1
  · have h0 := half_side hd hp' hb c s
    rw [perp hd hp₄ hb hc ho hs.1 le_rfl,hside c hc] at h0
    have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht,ht'⟩
    rw [error, ite_eq_left ht1, ← neg_mul, ← neg_mul]
    have hq : (∫ x in Ioo 0 1, SignedPerp.conditional p s x * SignedPerp.dens p x) = P/2 := by
      simpa only [SignedPerp.conditional,SignedPerp.cutoff,SignedPerp.dens,SignedPerp.norm,
        dens,sub_sub,one_add_one_eq_two] using h0
    have h := SignedPerp.lower hp hs hP hq (half_mass hd hp' hb) ht1
    simpa only [SignedPerp.conditional,SignedPerp.cutoff,SignedPerp.dens,SignedPerp.norm,
      dens,sub_sub,one_add_one_eq_two] using h
  · simp [error,ht']

end SphericalCovering.SignedUnit
