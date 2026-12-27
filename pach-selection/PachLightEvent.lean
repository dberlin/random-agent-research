module

public import PachLightRadial

/-! Before trimming, count light rows on an entire positive radial segment. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Matrix WithLp Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {I : Type*} [Fintype I] {D : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
  {v : I → Fin d → ℝ} {p : I → ℝ} {Q : Set (ShiftSpace i)}
  {A : Set (EuclideanSpace ℝ (Fin d))} {a b α : ℝ}

def lightEligible (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (a b : ℝ) (y : Fin d → ℝ) :
    Set (ShiftSpace i) :=
  {z | 0 < lightRatio D i y ∧ lightRatio D i y ≤ 1 ∧ lightBox i a b (lightCandidate D i y z)}

def lightPre (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : I → Fin d → ℝ) (a b : ℝ)
    (z : ShiftSpace i) : Finset I := univ.filter fun j => z ∈ lightEligible D i a b (v j)

def lightEvent (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : I → Fin d → ℝ) (p : I → ℝ)
    (Q : Set (ShiftSpace i)) (A : Set (EuclideanSpace ℝ (Fin d))) (a b α : ℝ) : Set (ShiftSpace i) :=
  {z | z ∈ Q ∧ lightDir D i z ∈ A ∧ ∑ j ∈ lightPre D i v a b z, p j < α}

theorem continuous_lightCandidate (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ) :
    Continuous (lightCandidate D i y) := by
  have := (lightPad i).continuous_of_finiteDimensional
  unfold lightCandidate; fun_prop

theorem measurableSet_lightEligible (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (a b : ℝ) (y : Fin d → ℝ) : MeasurableSet (lightEligible D i a b y) := by
  by_cases h : 0 < lightRatio D i y ∧ lightRatio D i y ≤ 1
  · simp only [lightEligible, h.1, h.2, true_and]
    exact (isClosed_lightBox i a b).measurableSet.preimage (continuous_lightCandidate D i y).measurable
  · simp [lightEligible, ← and_assoc, h]

theorem measurableSet_lightEvent (hQ : MeasurableSet Q) (hA : MeasurableSet A) :
    MeasurableSet (lightEvent D i v p Q A a b α) := by
  have hc := (lightRows D i).continuous_of_finiteDimensional
  refine hQ.inter ((hA.preimage (show Measurable (lightDir D i) by unfold lightDir; fun_prop)).inter
    (measurableSet_lt (f := fun z => ∑ j ∈ lightPre D i v a b z, p j) ?_
      (measurable_const (a := α))))
  simp only [lightPre, sum_filter]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lightEligible _ _ _ _ _) measurable_const measurable_const

theorem lightCone_subset (hc : Convex ℝ A) (hz : 0 ∈ A) :
    lightCone D i (lightEvent D i v p Q A a b α) ⊆ A := by
  rintro _ ⟨⟨s,z⟩, ⟨⟨hs,hs'⟩,_,h,_⟩,rfl⟩
  simpa using hc h hz hs.le (sub_nonneg.mpr hs') (show s+(1-s)=1 by ring)

/-- The largest radial coefficient is the largest height cutoff. All contributing
indices pass its replacement test, even with ties, repeats, or arbitrary row lengths. -/
theorem lightCone_overlap (D : Matrix (Fin d) (Fin d) ℝ)
    (hd : ∀ j, (D.updateRow i (v j)).det ≠ 0) (hp : ∀ j, 0 ≤ p j) (hα : 0 < α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbox : ∀ z ∈ Q, lightBox i a b (lightPad i z))
    (A : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ univ.filter (fun j => x ∈ lightCone (D.updateRow i (v j)) i
      (lightEvent (D.updateRow i (v j)) i v p Q A a b α)), p j) ≤ α := by
  let S := univ.filter (fun j => x ∈ lightCone (D.updateRow i (v j)) i
    (lightEvent (D.updateRow i (v j)) i v p Q A a b α))
  change (∑ j ∈ S, p j) ≤ α
  rcases S.eq_empty_or_nonempty with h | h
  · simpa [h] using hα.le
  let r (j : I) := (D.updateRow i x.ofLp).det / (D.updateRow i (v j)).det
  have hw (j : I) (hj : j ∈ S) : 0 < r j ∧ ∃ z ∈ lightEvent (D.updateRow i (v j)) i v p Q A a b α,
      r j • lightDir (D.updateRow i (v j)) i z = x := by
    obtain ⟨⟨t,w⟩,⟨ht,hw⟩,he⟩ := (mem_filter.mp hj).2
    have hh := lightDir_det (D.updateRow i (v j)) i w t
    change t • lightDir (D.updateRow i (v j)) i w = x at he
    rw [he, updateRow_idem] at hh
    have hr : r j = t := (div_eq_iff (hd j)).mpr hh
    exact ⟨hr.symm ▸ ht.1, w, hw, by rw [hr,he]⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image r h
  obtain ⟨hs,z,hz,he⟩ := hw j hj
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp k)) hz.2.2.le
  intro k hk
  obtain ⟨ht,w,hw',he'⟩ := hw k hk
  have hr := lightCandidate_of_ray (hd j) (i := i) (y := v k) (z := z) (w := w)
    hs ht (hmax k hk) (by rw [updateRow_idem, he, he'])
  exact mem_filter.mpr ⟨mem_univ _, hr.1, hr.2.1, hr.2.2.symm ▸
    lightBox_smul ha hb (hbox w hw'.1) ⟨hr.1.le,hr.2.1⟩⟩

/-- Integrate the overlap inequality for the remaining power of the determinant. -/
private theorem light_integral_overlap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : I → Set X} {B : Set X} {g : X → ℝ}
    (hm : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ B)
    (hi : IntegrableOn g B μ) (hg : ∀ x, 0 ≤ g x)
    (ho : ∀ x, ∑ j ∈ univ.filter (fun j => x ∈ S j), p j ≤ α) :
    (∑ j, p j * ∫ x in S j, g x ∂μ) ≤ α * ∫ x in B, g x ∂μ := by
  have hj (j : I) (_ : j ∈ univ) : Integrable (fun x => p j * (S j).indicator g x) (μ.restrict B) :=
    (Integrable.indicator hi (hm j)).const_mul _
  calc
    _ = ∫ x in B, ∑ j, p j * (S j).indicator g x ∂μ := by
      rw [integral_finsetSum _ hj]
      exact sum_congr rfl fun j _ => by
        rw [integral_const_mul, setIntegral_indicator (hm j), Set.inter_eq_self_of_subset_right (hsub j)]
    _ ≤ ∫ x in B, α * g x ∂μ := by
      refine integral_mono (integrable_finsetSum _ hj) (Integrable.const_mul hi α) fun x => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ho x) (hg x))
      rw [sum_mul, sum_filter]
      exact sum_le_sum fun j _ => by by_cases h : x ∈ S j <;> simp [h]
    _ = _ := integral_const_mul _ _

theorem light_det_continuous (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (n : ℕ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) => |(D.updateRow i y.ofLp).det| ^ n) := by
  apply Continuous.pow
  apply Continuous.abs
  apply Continuous.matrix_det
  refine continuous_matrix fun k l => ?_
  by_cases h : k = i
  · simp only [Matrix.updateRow_apply, ite_eq_left h]
    exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) l
  · simp only [Matrix.updateRow_apply, ite_eq_right h]
    exact continuous_const

/-- A full fiber bound with the exact radial and volume factors. -/
theorem light_fiber_bound (D : Matrix (Fin d) (Fin d) ℝ)
    (hd : ∀ j, (D.updateRow i (v j)).det ≠ 0) (hp : ∀ j, 0 ≤ p j) (hα : 0 < α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbox : ∀ z ∈ Q, lightBox i a b (lightPad i z))
    (hQ : MeasurableSet Q) (hA : IsCompact A) (hc : Convex ℝ A) (hz : 0 ∈ A) (n : ℕ) :
    (∑ j, p j * (|(D.updateRow i (v j)).det| ^ (n+1) * volume.real
      (lightEvent (D.updateRow i (v j)) i v p Q A a b α))) ≤
      ((d+n : ℕ) : ℝ) * (α * ∫ y in A, |(D.updateRow i y.ofLp).det| ^ n) := by
  let g := fun y : EuclideanSpace ℝ (Fin d) => |(D.updateRow i y.ofLp).det| ^ n
  let S := fun j => lightCone (D.updateRow i (v j)) i
    (lightEvent (D.updateRow i (v j)) i v p Q A a b α)
  have hi : IntegrableOn g A := (light_det_continuous D i n).continuousOn.integrableOn_compact hA
  have hsub (j) : S j ⊆ A := lightCone_subset hc hz
  have hm (j) : MeasurableSet (S j) := lightCone_measurable (hd j)
    (measurableSet_lightEvent hQ hA.measurableSet)
  have h := light_integral_overlap hm hsub hi (fun _ => by unfold g; positivity)
    (lightCone_overlap D hd hp hα ha hb hbox A)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he := lightCone_integral (hd j) (measurableSet_lightEvent (D := D.updateRow i (v j))
    (v := v) (p := p) (a := a) (b := b) (α := α) hQ hA.measurableSet) n
    (by simpa only [updateRow_idem] using hi.mono_set (hsub j))
  simp only [updateRow_idem] at he
  rw [← he, mul_left_comm]

end
end PachSelection
