module

public import PlanarClosed

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set Filter Topology

def height (θ : ℝ) (x : Plane) := sin θ*x 0 + cos θ*x 1

def point (θ h t : ℝ) : Plane := ![t*cos θ + h*sin θ, h*cos θ-t*sin θ]

lemma height_add (θ : ℝ) (x y : Plane) : height θ (x+y) = height θ x + height θ y := by
  simp only [height,Pi.add_apply]; ring

lemma height_smul (θ r : ℝ) (x : Plane) : height θ (r • x) = r * height θ x := by
  simp only [height,Pi.smul_apply,smul_eq_mul]; ring

lemma height_point (θ h t u : ℝ) : height (θ+u) (point θ h t) = h*cos u+t*sin u := by
  simp [height,point,Real.sin_add,Real.cos_add]
  linarith only [congrArg (fun z => (h*cos u+t*sin u)*z) (Real.sin_sq_add_cos_sq θ)]

lemma height_base (θ h t : ℝ) : height θ (point θ h t) = h := by
  simpa using height_point θ h t 0

lemma height_direction (θ u : ℝ) : height θ (direction u) = sin (u-θ) := by
  simp [height,direction,Real.sin_sub]; ring

lemma height_opposite (θ : ℝ) (x : Plane) : height (θ+π) x = -height θ x := by
  simp [height]; ring

lemma height_ray (θ h t u r w : ℝ) :
    height (θ+u) (point θ h t+r • direction (θ+w)) = h*cos u+t*sin u+r*sin (w-u) := by
  rw [height_add,height_point,height_smul,height_direction,add_sub_add_left_eq_sub]

lemma height_continuous {T : Type*} [TopologicalSpace T] {f : T → ℝ} {x : T → Plane}
    (hf : Continuous f) (hx : Continuous x) : Continuous (fun s => height (f s) (x s)) := by
  unfold height; fun_prop

/-- Only the two regularity properties used in the initial construction.
In particular the orientation is not an extra input to the laws. -/
structure RegularLaw (μ : Measure Plane) : Prop where
  line : ∀ θ h, μ.real {x | height θ x = h} = 0
  positive : ∀ U : Set Plane, IsOpen U → U.Nonempty → 0 < μ.real U

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

lemma quota_closed {T : Type*} [TopologicalSpace T] (μ : Measure Plane) [IsProbabilityMeasure μ]
    {E : T → Set Plane} (h : IsClosed {s : T × Plane | s.2 ∈ E s.1}) (c : ℝ) :
    IsClosed {s | c ≤ μ.real (E s)} := by
  rcases le_or_gt c 1 with hc | hc
  · exact closed_quota μ h hc
  have he (s : T) : ¬ c ≤ μ.real (E s) :=
    fun hs => hc.not_ge (hs.trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
  simp [he]

lemma continuous_probability {T : Type*} [TopologicalSpace T] {E D : T → Set Plane}
    (hE : IsClosed {s : T × Plane | s.2 ∈ E s.1}) (hD : IsClosed {s : T × Plane | s.2 ∈ D s.1})
    (he : ∀ s, μ.real (E s) + μ.real (D s) = 1) : Continuous (fun s => μ.real (E s)) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    have ho := (quota_closed μ (E := D) hD (1-c)).isOpen_compl
    have ht : t ∈ {s | 1-c ≤ μ.real (D s)}ᶜ := by
      change ¬ 1-c ≤ μ.real (D t)
      change c < μ.real (E t) at hc
      linarith only [hc,he t]
    filter_upwards [ho.mem_nhds ht] with s hs
    have hh : μ.real (D s) < 1-c := lt_of_not_ge hs
    linarith only [hh,he s]
  · intro c hc
    have ho := (quota_closed μ (E := E) hE c).isOpen_compl
    filter_upwards [ho.mem_nhds (show t ∈ {s | c ≤ μ.real (E s)}ᶜ from hc.not_ge)] with s hs
    exact lt_of_not_ge hs

lemma complement_measure {U V Z : Set Plane} (hu : MeasurableSet U) (h : Uᶜ ⊆ V)
    (h' : V ⊆ Uᶜ ∪ Z) (hz : μ.real Z = 0) : μ.real U + μ.real V = 1 := by
  have hlo := measureReal_mono (μ := μ) h
  have hhi := (measureReal_mono (μ := μ) h').trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hu] at hlo hhi
  linarith only [hlo,hhi,hz]

/-- Continuity including horizontal endpoints and moving line directions. -/
lemma RegularLaw.continuous_cut (H : RegularLaw μ) {T : Type*} [TopologicalSpace T]
    {a b u v : T → ℝ} (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s => μ.real {x | u s ≤ height (a s) x ∧ height (b s) x ≤ v s}) := by
  let E (s : T) := {x | u s ≤ height (a s) x ∧ height (b s) x ≤ v s}
  let D (s : T) := {x | height (a s) x ≤ u s ∨ v s ≤ height (b s) x}
  have c₁ := height_continuous (ha.comp (continuous_fst : Continuous (Prod.fst : T × Plane → T)))
    continuous_snd
  have c₂ := height_continuous (hb.comp (continuous_fst : Continuous (Prod.fst : T × Plane → T)))
    continuous_snd
  have hE : IsClosed {s : T × Plane | s.2 ∈ E s.1} :=
    (isClosed_le (hu.comp continuous_fst) c₁).inter (isClosed_le c₂ (hv.comp continuous_fst))
  have hD : IsClosed {s : T × Plane | s.2 ∈ D s.1} :=
    (isClosed_le c₁ (hu.comp continuous_fst)).union (isClosed_le (hv.comp continuous_fst) c₂)
  refine continuous_probability (E := E) (D := D) hE hD ?_
  intro s
  have hm : IsClosed (E s) := hE.preimage (show Continuous (fun x : Plane => (s,x)) by fun_prop)
  let Z := {x | height (a s) x = u s} ∪ {x | height (b s) x = v s}
  refine complement_measure (Z := Z) hm.measurableSet ?_ ?_ ?_
  · intro x hx
    change ¬ (u s ≤ height (a s) x ∧ height (b s) x ≤ v s) at hx
    change height (a s) x ≤ u s ∨ v s ≤ height (b s) x
    by_contra! hn; exact hx ⟨hn.1.le,hn.2.le⟩
  · rintro x (h | h)
    · rcases h.eq_or_lt with he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inl fun hx => he.not_ge hx.1
    · rcases h.eq_or_lt with he | he
      · exact Or.inr (Or.inr he.symm)
      · exact Or.inl fun hx => he.not_ge hx.2
  · exact le_antisymm ((measureReal_union_le _ _).trans (by rw [H.line,H.line,add_zero]))
      measureReal_nonneg

def upper (μ : Measure Plane) (θ h : ℝ) := μ.real {x | h ≤ height θ x}

lemma RegularLaw.continuous_upper (H : RegularLaw μ) :
    Continuous (fun z : ℝ × ℝ => upper μ z.1 z.2) := by
  have h := H.continuous_cut (T := ℝ × ℝ) continuous_fst (continuous_fst.add continuous_const :
    Continuous (fun s : ℝ × ℝ => s.1+π)) continuous_snd continuous_snd.neg
  simpa only [upper,Pi.add_apply,Pi.neg_apply,height_opposite,neg_le_neg_iff,and_self] using h

lemma RegularLaw.upper_add (H : RegularLaw μ) (θ h : ℝ) :
    upper μ θ h + upper μ (θ+π) (-h) = 1 := by
  simp only [upper,height_opposite,neg_le_neg_iff]
  have h₀ := height_continuous (f := fun _ : Plane => θ) continuous_const continuous_id
  refine complement_measure (Z := {x | height θ x = h})
    (isClosed_le continuous_const h₀).measurableSet ?_ ?_ (H.line _ _)
  · intro x hx
    change ¬ h ≤ height θ x at hx
    exact (lt_of_not_ge hx).le
  · intro x hx
    rcases (show height θ x ≤ h from hx).eq_or_lt with e | e
    · exact Or.inr e
    · exact Or.inl e.not_ge

end PachSelection.OppositeThirds
