module

public import PlanarPolar

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set

lemma direction_continuous : Continuous direction := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos.neg
  · exact Real.continuous_sin

def radius (p x : Plane) := √((x 0-p 0)^2 + (x 1-p 1)^2)

lemma radius_ray (p : Plane) (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radius p (p+r • direction u) = r := by
  have he : ((p+r • direction u) 0-p 0)^2 + ((p+r • direction u) 1-p 1)^2 = r^2 := by
    simp [direction]
    linarith only [congrArg (fun t => r^2*t) (Real.sin_sq_add_cos_sq u)]
  rw [radius,he,Real.sqrt_sq hr]

lemma sector_fraction (p x : Plane) (a b : ℝ) : x ∈ sector p a b ↔
    a ≤ b ∧ ∃ t ∈ Icc (0:ℝ) 1, x = p+radius p x • direction (a+t*(b-a)) := by
  constructor
  · rintro ⟨u,hu,r,hr,rfl⟩
    rw [radius_ray p u hr]
    refine ⟨hu.1.trans hu.2,?_⟩
    rcases (hu.1.trans hu.2).eq_or_lt with he | h
    · have ha : u = a := by linarith only [hu.1,hu.2,he]
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ha]⟩
    have hd := sub_pos.mpr h
    refine ⟨(u-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hu.1) hd.le,
      (div_le_one hd).mpr (by linarith only [hu.2])⟩,?_⟩
    rw [div_mul_cancel₀ _ hd.ne',show a+(u-a) = u by ring]
  · rintro ⟨h,t,ht,he⟩
    exact ⟨_,⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h)),
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) ht.2]⟩,_,Real.sqrt_nonneg _,he⟩

/-- Closed graph, with the apex, endpoints, and the test point all moving.
Backward intervals are empty, zero-width intervals are rays. -/
lemma closed_sector {T : Type*} [TopologicalSpace T] {p x : T → Plane} {a b : T → ℝ}
    (hp : Continuous p) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {s | x s ∈ sector (p s) (a s) (b s)} := by
  let J := Icc (0:ℝ) 1
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp isCompact_Icc
  let v (s : T × ↥J) := a s.1 + s.2.val*(b s.1-a s.1)
  let r (s : T × ↥J) := radius (p s.1) (x s.1)
  have cv : Continuous v := by unfold v; fun_prop
  have cr : Continuous r := by unfold r radius; fun_prop
  let E := {s : T × ↥J | x s.1 = p s.1+r s • direction (v s)}
  have ce : IsClosed E := isClosed_eq (hx.comp continuous_fst)
    ((hp.comp continuous_fst).add (cr.smul (direction_continuous.comp cv)))
  have he : {s | x s ∈ sector (p s) (a s) (b s)} = {s | a s ≤ b s} ∩ Prod.fst '' E := by
    ext s
    rw [mem_ofPred_eq,sector_fraction]
    constructor
    · rintro ⟨hle,t,ht,he⟩; exact ⟨hle,(s,⟨t,ht⟩),he,rfl⟩
    · rintro ⟨hle,⟨s,t⟩,he,rfl⟩; exact ⟨hle,t.val,t.property,he⟩
  rw [he]
  exact (isClosed_le ha hb).inter (isClosedMap_fst_of_compactSpace _ ce)

lemma sector_closed (p : Plane) (a b : ℝ) : IsClosed (sector p a b) :=
  closed_sector (p := fun _ => p) (x := id) (a := fun _ => a) (b := fun _ => b)
    continuous_const continuous_id continuous_const continuous_const

/-- Closed-mass passage for a moving closed graph. Testing against compact
subsets of the complement works even for measures charging the boundary. -/
lemma closed_quota {T Ω : Type*} [TopologicalSpace T] [MetricSpace Ω] [ProperSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : T → Set Ω} (h : IsClosed {s : T × Ω | s.2 ∈ E s.1}) {c : ℝ} (hc : c ≤ 1) :
    IsClosed {s | c ≤ μ.real (E s)} := by
  let K := {U : Set Ω // IsCompact U ∧ 1-c < μ.real U}
  have he : {s | c ≤ μ.real (E s)} = ⋂ U : K, {s | ∃ x ∈ U.val, x ∈ E s} := by
    ext s
    simp only [mem_iInter,mem_ofPred_eq]
    have hm : MeasurableSet (E s) := (show IsClosed (E s) from h.preimage
      (show Continuous (fun x : Ω => (s,x)) by fun_prop)).measurableSet
    constructor
    · intro hs U
      by_contra hn
      have hsub : U.val ⊆ (E s)ᶜ := fun x hx h' => hn ⟨x,hx,h'⟩
      have hm' := U.property.2.trans_le (measureReal_mono hsub)
      rw [probReal_compl_eq_one_sub hm] at hm'
      linarith only [hm',hs]
    · intro hU
      by_contra! bad
      have hl : ENNReal.ofReal (1-c) < μ (E s)ᶜ := by
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _),
          ENNReal.toReal_ofReal (sub_nonneg.mpr hc)]
        change 1-c < μ.real (E s)ᶜ
        rw [probReal_compl_eq_one_sub hm]
        linarith only [bad]
      obtain ⟨U,hsub,hcomp,hl'⟩ := hm.compl.exists_lt_isCompact hl
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ U),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hc)] at hl'
      obtain ⟨x,hx,hx'⟩ := hU ⟨U,hcomp,hl'⟩
      exact hsub hx hx'
  rw [he]
  refine isClosed_iInter fun U => ?_
  let : CompactSpace ↥U.val := isCompact_iff_compactSpace.mp U.property.1
  let f (s : T × ↥U.val) := (s.1,s.2.val)
  have eq : {s | ∃ x ∈ U.val, x ∈ E s} = Prod.fst '' (f ⁻¹' {s : T × Ω | s.2 ∈ E s.1}) := by
    ext s; constructor
    · rintro ⟨x,hx,hx'⟩; exact ⟨(s,⟨x,hx⟩),hx',rfl⟩
    · rintro ⟨⟨s,x⟩,hx,rfl⟩; exact ⟨x.val,x.property,hx⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (h.preimage (show Continuous f by unfold f; fun_prop))

end PachSelection.OppositeThirds
