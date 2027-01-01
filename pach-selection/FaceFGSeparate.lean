module

public import FaceFGProportion

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real Metric

variable {x y : Plane} {d e : ℝ → ℝ}

lemma path_radius (hne : x ≠ y) {t : ℝ} (ht : 0 ≤ t) : ‖path x y t-x‖/‖y-x‖ = t := by
  have h₁ : path x y t-x = t • (y-x) := by unfold path; module
  rw [h₁,norm_smul,Real.norm_of_nonneg ht,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))]

lemma interior_test (hne : x ≠ y) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hc : ContinuousOn d (Ioo 0 1)) (hp : 0 < d t) :
    ∃ g : Test, 0 < g (path x y t) ∧ ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ d s*g (path x y s) := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ((hc.continuousAt (isOpen_Ioo.mem_nhds ht)) (Ioi_mem_nhds hp))
  let g : Test := ⟨fun p => max 0 (r-dist (‖p-x‖/‖y-x‖) t),by fun_prop⟩
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : g (path x y s) = max 0 (r-dist s t) := by
    change max 0 (r-dist (‖path x y s-x‖/‖y-x‖) t) = _
    rw [path_radius hne hs.1.le]
  refine ⟨g,by rw [he t ht,dist_self,sub_zero,max_eq_right hr.le]; exact hr,?_⟩
  intro s hs
  rw [he s hs]
  by_cases hr' : dist s t < r
  · exact mul_nonneg (le_of_lt (hh (mem_ball.mpr hr'))) (le_max_left _ _)
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hr')),mul_zero]

lemma interior_order (hne : x ≠ y) (hc : ContinuousOn d (Ioo 0 1))
    (hi : ∀ g : Test, Integrable (fun t => d t*g (path x y t)) baseLaw)
    (hz : ∀ g : Test, weighted d x y g = 0) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : d t ≤ 0 := by
  by_contra! hp
  obtain ⟨g,hg,hs⟩ := interior_test hne ht hc hp
  let F := fun u => d u*g (path x y u)
  have hfc : ContinuousOn F (Ioo 0 1) := hc.mul (by unfold path; fun_prop)
  have h₁ : 0 < ∫ s, F s ∂baseLaw := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi g)).mpr
    · have ho : IsOpen ({u | 0 < F u} ∩ Ioo (0:ℝ) 1) := by
        apply isOpen_iff_mem_nhds.mpr
        intro s hh
        have h := isOpen_Ioo.mem_nhds hh.2
        exact Filter.inter_mem ((hfc.continuousAt h) (Ioi_mem_nhds hh.1)) h
      exact (ho.measure_pos volume ⟨t,mul_pos hp hg,ht⟩).trans_le (measure_mono fun _ hu => ⟨hu.1.ne',hu.2⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    exact hs s hs'
  exact h₁.ne' (hz g)

lemma interior_equal (hne : x ≠ y) (hd : ContinuousOn d (Ioo 0 1)) (he : ContinuousOn e (Ioo 0 1))
    (hi : ∀ g : Test, Integrable (fun t => d t*g (path x y t)) baseLaw)
    (hj : ∀ g : Test, Integrable (fun t => e t*g (path x y t)) baseLaw)
    (hh : ∀ g : Test, weighted d x y g = weighted e x y g) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : d t = e t := by
  have aux {u v : ℝ → ℝ} (hu : ContinuousOn u (Ioo 0 1)) (hv : ContinuousOn v (Ioo 0 1))
      (h₁ : ∀ g : Test, Integrable (fun t => u t*g (path x y t)) baseLaw)
      (h₂ : ∀ g : Test, Integrable (fun t => v t*g (path x y t)) baseLaw)
      (h₃ : ∀ g : Test, weighted u x y g = weighted v x y g) : u t ≤ v t := by
    apply sub_nonpos.mp
    refine interior_order hne (hu.sub hv) ?_ ?_ ht
    · intro g
      change Integrable (fun s => (u s-v s)*g (path x y s)) baseLaw
      simp only [sub_mul]
      exact (h₁ g).sub (h₂ g)
    intro g
    change (∫ s, (u s-v s)*g (path x y s) ∂baseLaw) = 0
    simp only [sub_mul]
    rw [integral_sub (h₁ g) (h₂ g)]
    exact sub_eq_zero.mpr (h₃ g)
  exact le_antisymm (aux hd he hi hj hh) (aux he hd hj hi (fun g => (hh g).symm))

end PachSelection.Orthant.NeedleSelection
