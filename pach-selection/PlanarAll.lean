module

public import PlanarTight

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real MeasureTheory Set Metric
variable {T : Type*} [TopologicalSpace T]
variable {ε : T → ℝ} {p : T → Plane} {a b c : T → ℝ}
variable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma closed_arc_mass (he : Continuous ε) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {s | 1/3 ≤ (smooth μ (ε s)).real (sector (p s) (a s) (b s))} := by
  let E (s : T) := perturb (ε s) ⁻¹' sector (p s) (a s) (b s)
  have hc : IsClosed {z : T × Plane × Plane | z.2 ∈ E z.1} :=
    closed_sector (hp.comp continuous_fst) (show Continuous
      (fun z : T × Plane × Plane => perturb (ε z.1) z.2) by unfold perturb; fun_prop)
      (ha.comp continuous_fst) (hb.comp continuous_fst)
  have hm (s : T) : IsClosed (sector (p s) (a s) (b s)) :=
    closed_sector continuous_const continuous_id continuous_const continuous_const
  have eq (s : T) : (smooth μ (ε s)).real (sector (p s) (a s) (b s)) = (μ.prod noise).real (E s) :=
    smooth_real μ _ (hm s).measurableSet
  simp only [eq]
  exact closed_quota (μ.prod noise) hc (by norm_num)

lemma closed_three (he : Continuous ε) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : IsClosed {s | ThreeAt (smooth μ (ε s)) (p s) (a s) (b s) (c s)} :=
  (closed_arc_mass μ he hp ha hb).inter ((closed_arc_mass μ he hp hb hc).inter
    (closed_arc_mass μ he hp hc (ha.add continuous_const)))

lemma closed_fan (he : Continuous ε) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : IsClosed {s | Fan (smooth μ (ε s)) (smooth ν (ε s)) (p s) (a s) (b s) (c s)} := by
  have hiff (s : T) : Fan (smooth μ (ε s)) (smooth ν (ε s)) (p s) (a s) (b s) (c s) ↔
      a s ≤ b s ∧ b s ≤ c s ∧ c s ≤ a s+2*π ∧ ThreeAt (smooth μ (ε s)) (p s) (a s) (b s) (c s) ∧
      ThreeAt (smooth ν (ε s)) (p s) (a s+π) (b s+π) (c s+π) :=
    ⟨fun h => ⟨h.ab,h.bc,h.ca,h.left,h.right⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  simp only [hiff]
  exact (isClosed_le ha hb).inter ((isClosed_le hb hc).inter
    ((isClosed_le hc (ha.add continuous_const)).inter ((closed_three μ he hp ha hb hc).inter
    (closed_three ν he hp (ha.add continuous_const) (hb.add continuous_const) (hc.add continuous_const)))))

/-- Project a compact set of fan parameters before passing to the limit.
Using closed quotas, rather than continuity of wedge masses, is essential
at atoms and costs no fraction of any color. -/
theorem all_fan : ∃ p a b c, Fan μ ν p a b c := by
  obtain ⟨R,hR⟩ := uniform_vertex μ ν
  let J := Icc (0:ℝ) (4*π)
  let L := closedBall (0:Plane) R ×ˢ J ×ˢ J ×ˢ J
  have hJ : IsCompact J := isCompact_Icc
  have hL : IsCompact L := (isCompact_closedBall _ _).prod (hJ.prod (hJ.prod hJ))
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL
  let F := {z : ℝ × ↥L | Fan (smooth μ z.1) (smooth ν z.1) z.2.val.1 z.2.val.2.1
    z.2.val.2.2.1 z.2.val.2.2.2}
  have hF : IsClosed F := by
    apply closed_fan μ ν continuous_fst <;> fun_prop
  have hc : IsClosed (Prod.fst '' F) := isClosedMap_fst_of_compactSpace _ hF
  have hs : Ioc (0:ℝ) 1 ⊆ Prod.fst '' F := by
    intro e he
    obtain ⟨p,a,b,c,ha,hf⟩ := regular_fan (smooth_regular μ he.1.ne') (smooth_regular ν he.1.ne')
    have hm : (p,a,b,c) ∈ L := by
      refine ⟨hR e ⟨he.1.le,he.2⟩ p a b c hf,⟨ha.1,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
      all_goals linarith only [ha.1,ha.2,hf.ab,hf.bc,hf.ca,pi_pos]
    exact ⟨(e,⟨(p,a,b,c),hm⟩),hf,rfl⟩
  have hz := closure_minimal hs hc
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at hz
  obtain ⟨⟨e,z⟩,hz',he⟩ := hz (left_mem_Icc.mpr (by norm_num))
  change e = 0 at he
  subst e
  change Fan (smooth μ 0) (smooth ν 0) z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2 at hz'
  rw [smooth_zero,smooth_zero] at hz'
  exact ⟨_,_,_,_,hz'⟩

theorem all_thirds : ∃ p θ, Thirds μ ν p θ := by
  obtain ⟨p,a,b,c,h⟩ := all_fan μ ν
  exact ⟨p,_,h.thirds⟩

theorem all_menu : ∃ p, MenuAt μ ν p := by
  obtain ⟨p,θ,h⟩ := all_thirds μ ν
  exact ⟨p,h.menu⟩

theorem planar_sixth : ∃ p, ∀ τ : Measure Plane, IsProbabilityMeasure τ →
    ∃ A B C : Set Plane, 1/6 ≤ μ.real A ∧ 1/6 ≤ ν.real B ∧ 1/6 ≤ τ.real C ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  obtain ⟨p,θ,h⟩ := all_thirds μ ν
  exact ⟨p,fun τ _ => h.select τ⟩

end PachSelection.OppositeThirds
