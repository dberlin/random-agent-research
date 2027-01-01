module

public import FaceFGNormalize

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real

variable {K : Set Plane} {w : Profile} {x y : Plane} {f : Test}

lemma Active.integrable_test {d : ℝ → ℝ} (hd : Active d) (x y : Plane) (g : Test) :
    Integrable (fun t => d t*g (path x y t)) baseLaw := by
  have hc : Continuous (fun t => g (path x y t)) := by unfold path; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ᵐ t ∂baseLaw, ‖g (path x y t)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  simp_rw [mul_comm (d _)]
  exact hd.int.bdd_mul hc.aestronglyMeasurable hb

lemma proportional (hv : Convex ℝ K) (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ normalized)
    (he : segmentLaw w x y ∈ (feasible (needles K) f).extremePoints ℝ)
    {d e : ℝ → ℝ} (hd : Active d) (he' : Active e)
    (hs : ∀ t, d t+e t = w.val t) (hf : 0 ≤ weighted d x y f) (hf' : 0 ≤ weighted e x y f)
    (g : Test) : weighted d x y g = mass d*segmentLaw w x y g := by
  have a : 0 < mass d := hd.mass
  have b : 0 < mass e := he'.mass
  have h₁ : mass d+mass e = 1 := by
    unfold NeedleSelection.mass
    rw [← integral_add hd.int he'.int]
    simp_rw [hs]
    change integralProfile w (fun _ => 1) = 1 at hw
    simpa only [integralProfile,mul_one] using hw
  have h₂ (t : Test) : weighted d x y t+weighted e x y t = segmentLaw w x y t := by
    unfold weighted
    rw [← integral_add (hd.integrable_test x y t) (he'.integrable_test x y t)]
    simp_rw [← add_mul,hs]; rfl
  have h₃ (g : Test) : mass d*normalizedLaw d x y g+mass e*normalizedLaw e x y g = segmentLaw w x y g := by
    unfold normalizedLaw
    rw [mul_div_cancel₀ _ a.ne',mul_div_cancel₀ _ b.ne',h₂]
  have ht := split_impossible he (hd.member hv hx hy) (he'.member hv hx hy)
    (div_nonneg hf a.le) (div_nonneg hf' b.le) a b h₁ h₃ g
  have hh := h₃ g
  rw [← ht,← add_mul,h₁,one_mul] at hh
  rw [← hh,normalizedLaw,mul_div_cancel₀ _ a.ne']

lemma lower_proportional (hv : Convex ℝ K) (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ normalized)
    (he : segmentLaw w x y ∈ (feasible (needles K) f).extremePoints ℝ)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hs : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (t-c)*f (path x y t)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ sliceLine a b c = w.val c/2 ∧
      ∀ g : Test, weighted (lower w a b) x y g = mass (lower w a b)*segmentLaw w x y g := by
  have ht : Continuous (fun t => f (path x y t)) := by unfold path; fun_prop
  obtain ⟨a,b,ha,hb,hc',hm⟩ := cap_exists w ht hc hs
  obtain ⟨hl,hu⟩ := active_cap hw hc ha hb hc'
  have h₀ : weighted (lower w a b) x y f = segmentLaw w x y f/2 := hm
  have h₁ : ∀ t, lower w a b t+upper w a b t = w.val t := fun t => by unfold upper; ring
  have h₂ : weighted (lower w a b) x y f+weighted (upper w a b) x y f = segmentLaw w x y f := by
    unfold weighted
    rw [← integral_add (hl.integrable_test x y f) (hu.integrable_test x y f)]
    simp_rw [← add_mul,h₁]; rfl
  have hf : 0 ≤ segmentLaw w x y f := he.1.2
  exact ⟨a,b,ha,hb,hc',proportional hv hx hy hw he hl hu h₁
    (by linarith only [hf,h₀]) (by linarith only [hf,h₀,h₂])⟩

end PachSelection.Orthant.NeedleSelection
