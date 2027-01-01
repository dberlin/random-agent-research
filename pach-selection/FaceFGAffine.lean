module

public import FaceFGSeparate

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real

variable {K : Set Plane} {w : Profile} {x y : Plane} {f : Test}

lemma strict_affine (hv : Convex ℝ K) (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) (hw : w ∈ normalized)
    (he : segmentLaw w x y ∈ (feasible (needles K) f).extremePoints ℝ)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hs : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (t-c)*f (path x y t)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ t ∈ Ioo (0:ℝ) 1, w.val t = sliceLine a b t := by
  obtain ⟨a,b,ha,hb,he',h⟩ := lower_proportional hv hx hy hw he hc hs
  let m := mass (lower w a b)
  have hl := (active_cap hw hc ha hb he').1
  have hi (g : Test) : Integrable (fun t => m*w.val t*g (path x y t)) baseLaw := by
    have hg : Continuous (fun t => g (path x y t)) := by unfold path; fun_prop
    simp_rw [mul_assoc]
    exact (profile_weighted w hg (profile_inside w) (fun t => ⟨(w.property.1 t).1,le_rfl⟩)).const_mul m
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : min (w.val t) (sliceLine a b t) = m*w.val t := by
    rw [← lower_eq w ha hb (Ioo_subset_Icc_self ht)]
    apply interior_equal hne (lower_cont w a b) (continuousOn_const.mul (profile_inside w))
      (hl.integrable_test x y) hi _ ht
    intro g
    rw [h]
    change m*(∫ t, w.val t*g (path x y t) ∂baseLaw) =
      ∫ t, m*w.val t*g (path x y t) ∂baseLaw
    simp_rw [mul_assoc m]
    rw [integral_const_mul]
  have hc' := hh c hc
  have hp := profile_pos hw hc
  rw [he',min_eq_right (half_le_self hp.le)] at hc'
  have hm : m = 1/2 := mul_right_cancel₀ hp.ne' (by linarith only [hc'])
  refine ⟨2*a,2*b,by positivity,by positivity,?_⟩
  intro t ht
  have ht' := hh t ht
  rw [hm] at ht'
  have h₁ : sliceLine a b t < w.val t := by
    by_contra! h₁
    rw [min_eq_left h₁] at ht'
    linarith only [ht',profile_pos hw ht]
  rw [min_eq_right h₁.le] at ht'
  unfold sliceLine at ht' ⊢
  linarith only [ht']

lemma affine_mass (hw : w ∈ normalized) {a b : ℝ}
    (h : ∀ t ∈ Ioo (0:ℝ) 1, w.val t = sliceLine a b t) : a+b = 2 := by
  have he : (∫ t in (0:ℝ)..1, sliceLine a b t) = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    change integralProfile w (fun _ => 1) = 1 at hw
    refine Eq.trans ?_ hw
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change sliceLine a b t = w.val t*1
    rw [mul_one,h t ht]
  have eq (t : ℝ) : sliceLine a b t = a+t*(b-a) := by unfold sliceLine; ring
  simp_rw [eq] at he
  rw [intervalIntegral.integral_add intervalIntegrable_const (by exact (continuous_id'.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id,smul_eq_mul] at he
  linarith only [he]

end PachSelection.Orthant.NeedleSelection
