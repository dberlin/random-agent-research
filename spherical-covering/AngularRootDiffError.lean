module

public import ExteriorConeCurvature

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Set
open Exterior.C16.Cone (diffAt)

local notation "I" => Icc (-3.5 : ℝ) 3.5
variable {f g D D' : ℝ → ℝ} {r x ε : ℝ}

/-- Apply the mean value theorem to the error itself: the two divided
values must be compared at a *single* intermediate point. -/
private lemma secant_error (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r)
    (hd : ∀ y ∈ I, HasDerivAt (f-g) (D y) y) :
    ∃ y ∈ uIcc r x, diffAt r f x - diffAt r g x = D y := by
  have hs : Icc (min r x) (max r x) ⊆ I := uIcc_subset_Icc hr hx
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (f-g) D (min_lt_max.mpr hne.symm)
    (fun u hu => (hd u (hs hu)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (hs (Ioo_subset_Icc_self hu)))
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  have hm : slope (f-g) (min r x) (max r x) = slope (f-g) r x := by
    rcases le_total r x with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,slope_comm]
  rw [he,← slope_def_field,hm,slope_def_field]
  simp only [diffAt,ite_eq_right hne,Pi.sub_apply,← sub_div]
  rw [sub_sub_sub_comm]

theorem first_error_of_hasDerivAt (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r)
    (hd : ∀ y ∈ I, HasDerivAt (f-g) (D y) y) (hb : ∀ y ∈ I, |D y| ≤ ε) :
    |diffAt r f x - diffAt r g x| ≤ ε := by
  obtain ⟨y,hy,he⟩ := secant_error hr hx hne hd
  rw [he]
  exact hb y (uIcc_subset_Icc hr hx hy)

/-- Only the second derivative of the error needs a uniform bound. The
first derivative at the axis cancels the repeated node of the inner secant. -/
theorem second_error_of_hasDerivAt (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hd : ∀ y ∈ I, HasDerivAt (f-g) (D y) y)
    (hdd : ∀ y ∈ I, HasDerivAt D (D' y) y) (hb : ∀ y ∈ I, |D' y| ≤ ε) :
    |diffAt r (diffAt r f) x - diffAt r (diffAt r g) x| ≤ ε := by
  obtain ⟨y,hy,he⟩ := secant_error hr hx hne hd
  have h := (convex_Icc (-3.5:ℝ) 3.5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := D) (f' := D') (fun u hu => (hdd u hu).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hb u hu) hr (uIcc_subset_Icc hr hx hy)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  have step (F : ℝ → ℝ) : diffAt r (diffAt r F) x = (diffAt r F x - deriv F r)/(x-r) := by
    simp [diffAt,hne]
  rw [step,step,← sub_div,sub_sub_sub_comm,he,← deriv_sub hf hg,(hd r hr).deriv,
    abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy)
    ((abs_nonneg _).trans (hb r hr)))

theorem first_error (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r)
    (hd : ∀ y ∈ I, DifferentiableAt ℝ (f-g) y) (hb : ∀ y ∈ I, |deriv (f-g) y| ≤ ε) :
    |diffAt r f x - diffAt r g x| ≤ ε :=
  first_error_of_hasDerivAt hr hx hne (fun y hy => (hd y hy).hasDerivAt) hb

theorem second_error (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hd : ∀ y ∈ I, DifferentiableAt ℝ (f-g) y)
    (hdd : ∀ y ∈ I, DifferentiableAt ℝ (deriv (f-g)) y)
    (hb : ∀ y ∈ I, |deriv (deriv (f-g)) y| ≤ ε) :
    |diffAt r (diffAt r f) x - diffAt r (diffAt r g) x| ≤ ε :=
  second_error_of_hasDerivAt hr hx hne hf hg (fun y hy => (hd y hy).hasDerivAt)
    (fun y hy => (hdd y hy).hasDerivAt) hb

end SphericalCovering.AngularLoss.AngularRoot.Cell
