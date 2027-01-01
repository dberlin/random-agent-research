module

public import PlanarTwoCrossings
public import PlanarWedge

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set MeasureTheory

/-- A growing angular interval on an upper half-turn. For the two end
behaviors in the intercept it suffices to test the vertical ray. -/
structure Sweep (F : FanMass) : Prop where
  cont : Continuous (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2)
  zero : ∀ h t, F h t 0 = 0
  full : ∀ h t, F h t π = F h 0 π
  angle : ∀ h t, StrictMonoOn (F h t) (Icc 0 π)
  move : ∀ h u, u ∈ Ioo (0:ℝ) π → StrictMono (fun t => F h t u)
  small : ∀ h c, 0 < c → c ≤ 1 → ∃ t, F h t (π/2) < c
  large : ∀ h c, 0 ≤ c → c < F h 0 π → ∃ t, c < F h t (π/2)
  bound : ∀ h, F h 0 π ≤ 1

def opposite (F : FanMass) : FanMass := fun h t u => F (-h) (-t) u

def dual (F : FanMass) : FanMass := fun h t u => F (-h) 0 π - F (-h) (-t) (π-u)

variable {F G : FanMass}

lemma Sweep.dual_sweep (f : Sweep F) : Sweep (dual F) := by
  constructor
  · have hc := f.cont.comp (show Continuous
      (fun z : (ℝ × ℝ) × ℝ => ((-z.1.1,(0:ℝ)),π)) by fun_prop)
    exact hc.sub (f.cont.comp (show Continuous
      (fun z : (ℝ × ℝ) × ℝ => ((-z.1.1,-z.1.2),π-z.2)) by fun_prop))
  · intro h t; rw [dual,sub_zero,f.full (-h) (-t),sub_self]
  · intro h t; simp [dual,f.zero]
  · intro h t u hu v hv huv
    exact sub_lt_sub_left (f.angle (-h) (-t) (show π-v ∈ Icc (0:ℝ) π by
      constructor <;> linarith only [hv.1,hv.2]) (show π-u ∈ Icc (0:ℝ) π by
      constructor <;> linarith only [hu.1,hu.2]) (by linarith only [huv])) _
  · intro h u hu a b hab
    exact sub_lt_sub_left (f.move (-h) (π-u) (by constructor <;> linarith only [hu.1,hu.2])
      (neg_lt_neg hab)) _
  · intro h c hc _
    have hh : ∃ t, F (-h) 0 π-c < F (-h) t (π/2) := by
      rcases le_or_gt 0 (F (-h) 0 π-c) with h₀ | h₀
      · exact f.large _ _ h₀ (by linarith only [hc])
      · refine ⟨0,h₀.trans ?_⟩
        exact (f.zero (-h) 0).symm.trans_lt (f.angle (-h) 0 (left_mem_Icc.mpr pi_pos.le)
          (show π/2 ∈ Icc (0:ℝ) π from ⟨by positivity,by linarith only [pi_pos]⟩) (by positivity))
    obtain ⟨t,ht⟩ := hh
    refine ⟨-t,?_⟩
    rw [dual,neg_neg,show π-π/2 = π/2 by ring]
    linarith only [ht]
  · intro h c hc hc'
    simp only [dual,sub_self,f.zero,sub_zero] at hc'
    obtain ⟨t,ht⟩ := f.small (-h) (F (-h) 0 π-c) (sub_pos.mpr hc') (by linarith only [hc,f.bound (-h)])
    refine ⟨-t,?_⟩
    rw [dual,neg_neg,show π-π/2 = π/2 by ring]
    linarith only [ht]
  · intro h; simp only [dual,sub_self,f.zero,sub_zero]; exact f.bound _

lemma low_closed {A B : FanMass}
    (hA : Continuous (fun z : (ℝ × ℝ) × ℝ => A z.1.1 z.1.2 z.2))
    (hB : Continuous (fun z : (ℝ × ℝ) × ℝ => B z.1.1 z.1.2 z.2)) :
    IsClosed {z : ℝ × ℝ | Low A B z.1 z.2} := by
  let J := Icc (0:ℝ) π
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (z : (ℝ × ℝ) × ↥J) := (z.1,z.2.val)
  have hf : Continuous f := by unfold f; fun_prop
  let E := {z : (ℝ × ℝ) × ↥J | A z.1.1 z.1.2 z.2.val ≤ 1/3 ∧ 1/3 ≤ B z.1.1 z.1.2 z.2.val}
  have he : IsClosed E := (isClosed_le (hA.comp hf) continuous_const).inter
    (isClosed_le continuous_const (hB.comp hf))
  have eq : {z : ℝ × ℝ | Low A B z.1 z.2} = Prod.fst '' E := by
    ext z; constructor
    · rintro ⟨u,hu,h⟩; exact ⟨(z,⟨u,hu⟩),h,rfl⟩
    · rintro ⟨⟨z,u⟩,h,rfl⟩; exact ⟨u.val,u.property,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ he

lemma Sweep.crossing (f : Sweep F) (g : Sweep G) : Crossing F (opposite G) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => opposite G z.1.1 z.1.2 z.2) :=
    g.cont.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => ((-z.1.1,-z.1.2),z.2)) by fun_prop)
  have hmid : π/2 ∈ Ioo (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  have hmid' := Ioo_subset_Icc_self hmid
  refine ⟨low_closed f.cont hc,low_closed hc f.cont,f.zero,(fun h t => g.zero (-h) (-t)),f.full,
    ?_,f.angle,(fun h t => g.angle (-h) (-t)),f.move,?_,?_,?_,?_⟩
  · intro h t; simp only [opposite,neg_zero]; exact g.full _ _
  · intro h u hu a b hab; exact g.move _ _ hu (neg_lt_neg hab)
  · intro h t ha
    have hcont : Continuous (F h t) := f.cont.comp
      (show Continuous (fun u : ℝ => ((h,t),u)) by fun_prop)
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc pi_pos.le hcont.continuousOn
      (show (1:ℝ)/3 ∈ Icc (F h t 0) (F h t π) by rw [f.zero,f.full]; exact ⟨by norm_num,ha⟩)
    exact ⟨u,hu,he⟩
  · intro h hb
    simp only [opposite,neg_zero] at hb
    obtain ⟨s,hs⟩ := f.small h (1/3) (by norm_num) (by norm_num)
    obtain ⟨t,ht⟩ := g.large (-h) _ (by norm_num) hb
    let r := min s (-t)
    refine ⟨r,?_⟩
    rintro ⟨u,hu,h₁,h₂⟩
    rcases le_total u (π/2) with e | e
    · exact hs.not_ge ((h₂.trans ((f.angle h r).monotoneOn hu hmid' e)).trans
        ((f.move h _ hmid).monotone (min_le_left _ _)))
    · have hr : t ≤ -r := by unfold r; linarith only [min_le_right s (-t)]
      exact ht.not_ge ((((g.move (-h) _ hmid).monotone hr).trans
        ((g.angle (-h) (-r)).monotoneOn hmid' hu e)).trans h₁)
  · intro h ha
    obtain ⟨s,hs⟩ := f.large h _ (by norm_num) ha
    obtain ⟨t,ht⟩ := g.small (-h) (1/3) (by norm_num) (by norm_num)
    let r := max s (-t)
    refine ⟨r,?_⟩
    rintro ⟨u,hu,h₁,h₂⟩
    rcases le_total u (π/2) with e | e
    · have hr : -r ≤ t := by unfold r; linarith only [le_max_right s (-t)]
      exact ht.not_ge ((h₂.trans ((g.angle (-h) (-r)).monotoneOn hu hmid' e)).trans
        ((g.move (-h) _ hmid).monotone hr))
    · exact hs.not_ge ((((f.move h _ hmid).monotone (le_max_left s (-t))).trans
        ((f.angle h r).monotoneOn hmid' hu e)).trans h₁)

lemma RegularLaw.sweep {μ : Measure Plane} [IsProbabilityMeasure μ] (H : RegularLaw μ) (θ : ℝ) :
    Sweep (leftMass μ θ) := by
  have hw (h t : ℝ) : wedge θ h t (π/2) = {x | h ≤ height θ x ∧ height (θ+π/2) x ≤ t} := by
    simp [wedge]
  refine ⟨H.left_continuous θ,H.left_zero θ,by intros; rw [leftMass_end,leftMass_end],
    H.left_strict θ,(fun h _ hu => H.left_move θ h hu),?_,?_,?_⟩
  · intro h c hc hc'
    obtain ⟨r,hr⟩ := small_tail μ (θ+π/2+π) hc hc'
    refine ⟨-r,?_⟩
    rw [leftMass,hw]
    refine lt_of_le_of_lt (measureReal_mono ?_) hr
    intro x hx; rw [mem_ofPred_eq,height_opposite]; exact le_neg.mpr hx.2
  · intro h c hc hc'
    rw [leftMass_end] at hc'
    have h₁ : upper μ θ h ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    obtain ⟨t,ht⟩ := small_tail μ (θ+π/2) (sub_pos.mpr hc') (by linarith only [hc,h₁])
    have hs : {x | h ≤ height θ x} ⊆ wedge θ h t (π/2) ∪ {x | t ≤ height (θ+π/2) x} := by
      rw [hw]
      intro x hx; rcases le_total (height (θ+π/2) x) t with e | e
      · exact Or.inl ⟨hx,e⟩
      · exact Or.inr e
    have h₂ : upper μ θ h ≤ leftMass μ θ h t (π/2)+upper μ (θ+π/2) t :=
      (measureReal_mono hs).trans (measureReal_union_le _ _)
    exact ⟨t,by linarith only [ht,h₂]⟩
  · intro h; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

end PachSelection.OppositeThirds
