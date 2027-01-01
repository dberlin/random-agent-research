module

public import PlanarMedian
public import PlanarCrossing

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set

def wedge (θ h t u : ℝ) : Set Plane :=
  {x | h ≤ height θ x ∧ height (θ+u) x ≤ h*cos u+t*sin u}

def leftMass (μ : Measure Plane) (θ : ℝ) : FanMass := fun h t u => μ.real (wedge θ h t u)

lemma wedge_closed (θ h t u : ℝ) : IsClosed (wedge θ h t u) :=
  (isClosed_le continuous_const (height_continuous continuous_const continuous_id)).inter
    (isClosed_le (height_continuous continuous_const continuous_id) continuous_const)

lemma wedge_zero (θ h t : ℝ) : wedge θ h t 0 = {x | height θ x = h} := by
  ext x
  simp only [wedge,mem_ofPred_eq,add_zero,Real.cos_zero,Real.sin_zero,mul_zero,mul_one]
  exact ⟨fun z => z.2.antisymm z.1,fun z => ⟨z.ge,z.le⟩⟩

lemma leftMass_end (μ : Measure Plane) (θ h t : ℝ) : leftMass μ θ h t π = upper μ θ h := by
  simp [leftMass,wedge,upper,height_opposite]

lemma point_coordinates (θ : ℝ) (x : Plane) : point θ (height θ x) (cos θ*x 0-sin θ*x 1) = x := by
  ext i
  fin_cases i <;> simp [point,height]
  · linarith only [congrArg (fun z => x 0*z) (Real.sin_sq_add_cos_sq θ)]
  · linarith only [congrArg (fun z => x 1*z) (Real.sin_sq_add_cos_sq θ)]

lemma height_decompose (θ u : ℝ) (x : Plane) :
    height (θ+u) x = height θ x*cos u+(cos θ*x 0-sin θ*x 1)*sin u := by
  have h := height_point θ (height θ x) (cos θ*x 0-sin θ*x 1) u
  rwa [point_coordinates] at h

lemma wedge_nested {θ h t u v : ℝ} (hu : 0 < u) (hv : v ≤ π) (huv : u ≤ v) :
    wedge θ h t u ⊆ wedge θ h t v := by
  rintro x ⟨hh,he⟩
  refine ⟨hh,?_⟩
  rcases hv.eq_or_lt with e' | e'
  · rw [e',height_opposite,Real.cos_pi,Real.sin_pi]; linarith only [hh]
  have su := Real.sin_pos_of_pos_of_lt_pi hu (huv.trans_lt e')
  have sv := Real.sin_nonneg_of_nonneg_of_le_pi (hu.le.trans huv) hv
  have sd := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr huv) (show v-u ≤ π by linarith)
  rw [height_decompose] at he ⊢
  rw [Real.sin_sub] at sd
  apply le_of_mul_le_mul_right _ su
  linarith only [mul_le_mul_of_nonneg_right he sv,mul_nonneg (sub_nonneg.mpr hh) sd]

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma RegularLaw.left_zero (H : RegularLaw μ) (θ h t : ℝ) : leftMass μ θ h t 0 = 0 := by
  rw [leftMass,wedge_zero,H.line]

lemma RegularLaw.left_continuous (H : RegularLaw μ) (θ : ℝ) :
    Continuous (fun s : (ℝ × ℝ) × ℝ => leftMass μ θ s.1.1 s.1.2 s.2) := by
  unfold leftMass wedge
  apply H.continuous_cut <;> fun_prop

lemma RegularLaw.left_strict (H : RegularLaw μ) (θ h t : ℝ) :
    StrictMonoOn (leftMass μ θ h t) (Icc 0 π) := by
  intro u hu v hv huv
  let w := (u+v)/2
  have hw₁ : u < w := by unfold w; linarith only [huv]
  have hw₂ : w < v := by unfold w; linarith only [huv]
  let x := point θ h t + (1:ℝ) • direction (θ+w)
  have h₀ : h < height θ x := by
    have h' := height_ray θ h t 0 1 w
    simp only [add_zero,Real.cos_zero,Real.sin_zero,mul_one,one_mul,mul_zero,sub_zero] at h'
    change h < height θ (point θ h t + (1:ℝ) • direction (θ+w))
    rw [h']
    exact lt_add_of_pos_right _ (Real.sin_pos_of_pos_of_lt_pi (hu.1.trans_lt hw₁) (hw₂.trans_le hv.2))
  have h₁ : h*cos u+t*sin u < height (θ+u) x := by
    unfold x; rw [height_ray,one_mul]
    exact lt_add_of_pos_right _ (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw₁)
      (by linarith only [hu.1,hv.2,hw₂]))
  have h₂ : height (θ+v) x < h*cos v+t*sin v := by
    unfold x; rw [height_ray,one_mul,show w-v = -(v-w) by ring,Real.sin_neg]
    linarith only [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw₂) (by linarith only [hu.1,hv.2,hw₁])]
  let U := {y | h < height θ y} ∩ {y | h*cos u+t*sin u < height (θ+u) y} ∩
    {y | height (θ+v) y < h*cos v+t*sin v}
  have c (a : ℝ) : Continuous (height a) := height_continuous continuous_const continuous_id
  have ho : IsOpen U := ((isOpen_lt continuous_const (c θ)).inter
    (isOpen_lt continuous_const (c (θ+u)))).inter (isOpen_lt (c (θ+v)) continuous_const)
  have hn : U.Nonempty := ⟨x,⟨h₀,h₁⟩,h₂⟩
  have hs : U ⊆ wedge θ h t v := fun y hy =>
    ⟨(show h < height θ y from hy.1.1).le,(show height (θ+v) y < h*cos v+t*sin v from hy.2).le⟩
  rcases hu.1.eq_or_lt with e | e
  · rw [← e,H.left_zero]; exact (H.positive U ho hn).trans_le (measureReal_mono hs)
  exact H.strict (wedge_nested e hv.2 huv.le) ho hn hs
    (Set.disjoint_left.mpr fun y hy hu =>
      (show h*cos u+t*sin u < height (θ+u) y from hu.1.2).not_ge hy.2)

lemma RegularLaw.left_move (H : RegularLaw μ) (θ h : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) π) :
    StrictMono (fun t => leftMass μ θ h t u) := by
  intro a b hab
  have hs := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  let t := (a+b)/2-cos u/sin u
  let U := {x | h < height θ x} ∩ {x | h*cos u+a*sin u < height (θ+u) x} ∩
    {x | height (θ+u) x < h*cos u+b*sin u}
  have c (v : ℝ) : Continuous (height v) := height_continuous continuous_const continuous_id
  have ho : IsOpen U := ((isOpen_lt continuous_const (c θ)).inter
    (isOpen_lt continuous_const (c (θ+u)))).inter (isOpen_lt (c (θ+u)) continuous_const)
  have h₁ : (h+1)*cos u+t*sin u = h*cos u+((a+b)/2)*sin u := by
    unfold t; rw [sub_mul ((a+b)/2),div_mul_cancel₀ _ hs.ne']; ring
  have hn : U.Nonempty := by
    refine ⟨point θ (h+1) t,⟨?_,?_⟩,?_⟩
    · rw [mem_ofPred_eq,height_base]; exact lt_add_one _
    · rw [mem_ofPred_eq,height_point,h₁]; linarith only [mul_lt_mul_of_pos_right hab hs]
    · rw [mem_ofPred_eq,height_point,h₁]; linarith only [mul_lt_mul_of_pos_right hab hs]
  refine H.strict (A := wedge θ h a u) (B := wedge θ h b u) ?_ ho hn
    (fun y hy => ⟨(show h < height θ y from hy.1.1).le,
      (show height (θ+u) y < h*cos u+b*sin u from hy.2).le⟩)
    (Set.disjoint_left.mpr fun y hy hu =>
      (show h*cos u+a*sin u < height (θ+u) y from hu.1.2).not_ge hy.2)
  exact fun _ h => ⟨h.1,h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab.le hs.le))⟩

end PachSelection.OppositeThirds
