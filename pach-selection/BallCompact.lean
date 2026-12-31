module

public import PachPolarModel
public import PachBodyChart
public import PachSteiner

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection PolarComparison MeasureTheory Finset Metric
open scoped ENNReal

abbrev Tuple (m : ℕ) := Fin (m+1) → V m
variable {m : ℕ}

def energy (v : Tuple m) := ∑ i, ‖v i‖ ^ 2

def captured (r : ℝ) (v : Tuple m) := volume (closedBall 0 r ∩ simplex v)

lemma area (v : Tuple m) : volume.real (simplex v) = |(ballAugment v).det| / (m.factorial:ℝ) := by
  rw [simplex_hull,BodyCone.hull_volume]

lemma area_continuous (m : ℕ) : Continuous (fun v : Tuple m => volume.real (simplex v)) := by
  have h : Continuous (ballAugment (k:=m)) := by
    refine continuous_matrix fun i j => ?_
    cases j using Fin.cases with
    | zero => simp only [ballAugment_zero]; fun_prop
    | succ j => simp only [ballAugment_succ]; fun_prop
  simp_rw [area]
  exact h.matrix_det.abs.div_const _

private lemma compact_coefficients (m : ℕ) : IsCompact (bary m) := by
  have closed : IsClosed (bary m) := by
    change IsClosed (Set.Ici (0 : Fin (m+1) → ℝ) ∩ {c | ∑ i, c i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a:=(0 : Fin (m+1) → ℝ)) (b:=1)).of_isClosed_subset closed ?_
  intro c hc
  exact ⟨hc.1,fun i => (single_le_sum (f:=c) (fun j _ => hc.1 j) (mem_univ i)).trans_eq hc.2⟩

/-- Hitting a closed set is closed in the vertex tuple, including at
    degenerate tuples. Only the coefficients must live in a compact set. -/
lemma hits_closed {K : Set (V m)} (h : IsClosed K) :
    IsClosed {v : Tuple m | ∃ x ∈ simplex v, x ∈ K} := by
  let S := bary m
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp (compact_coefficients m)
  let f := fun p : Tuple m × ↥S => ∑ i, p.2.val i • p.1 i
  have c : Continuous f := by
    unfold f
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)
  have e : {v : Tuple m | ∃ x ∈ simplex v, x ∈ K} = Prod.fst '' (f ⁻¹' K) := by
    ext v
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hx⟩
      exact ⟨(v,⟨a,ha⟩),hx,rfl⟩
    · rintro ⟨⟨w,a⟩,hx,rfl⟩
      exact ⟨_,⟨a.val,a.property,rfl⟩,hx⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (h.preimage c)

lemma overlap_closed (m : ℕ) (r : ℝ) (a : ℝ≥0∞) :
    IsClosed {v : Tuple m | a ≤ captured r v} := by
  let bad := {U : Set (V m) // IsOpen U ∧ volume U < a}
  have e : {v : Tuple m | a ≤ captured r v} =
      ⋂ U : bad, {v : Tuple m | ∃ x ∈ simplex v, x ∈ closedBall 0 r ∩ U.valᶜ} := by
    ext v
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro h U
      by_contra miss
      apply (U.property.2.trans_le h).not_ge
      unfold captured
      apply measure_mono
      intro x hx
      exact Classical.byContradiction fun hn => miss ⟨x,hx.2,hx.1,hn⟩
    · intro h
      by_contra! small
      obtain ⟨U,sub,op,lt⟩ := (closedBall (0:V m) r ∩ simplex v).exists_isOpen_lt_of_lt a
        (show volume _ < a from small)
      obtain ⟨x,hx,b,n⟩ := h ⟨U,op,lt⟩
      exact n (sub ⟨b,hx⟩)
  rw [e]
  exact isClosed_iInter fun U => hits_closed (isClosed_closedBall.inter U.property.1.isClosed_compl)

/-- Minimize rather than taking an unbounded maximizing sequence. -/
theorem minimizer (v : Tuple m) (r : ℝ) :
    ∃ w : Tuple m, volume.real (simplex w) = volume.real (simplex v) ∧ captured r v ≤ captured r w ∧
      ∀ z : Tuple m, volume.real (simplex z) = volume.real (simplex w) → captured r w ≤ captured r z →
        energy w ≤ energy z := by
  have c : Continuous (energy (m:=m)) := by unfold energy; fun_prop
  let K := {w : Tuple m | volume.real (simplex w) = volume.real (simplex v)} ∩
    {w | captured r v ≤ captured r w} ∩ {w | energy w ≤ energy v}
  have hc : IsClosed K := ((isClosed_eq (area_continuous m) continuous_const).inter
    (overlap_closed m r (captured r v))).inter (isClosed_le c continuous_const)
  have compact : IsCompact K := by
    apply (isCompact_closedBall (0 : Tuple m) (Real.sqrt (energy v))).of_isClosed_subset hc
    intro w hw
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    exact (single_le_sum (f:=fun j => ‖w j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hw.2
  have mem : v ∈ K := ⟨⟨rfl,le_refl (captured r v)⟩,le_refl (energy v)⟩
  obtain ⟨w,hw,h⟩ := compact.exists_isMinOn ⟨v,mem⟩ c.continuousOn
  refine ⟨w,hw.1.1,hw.1.2,fun z he ho => ?_⟩
  by_cases b : energy z ≤ energy v
  · exact h (show z ∈ K from ⟨⟨he.trans hw.1.1,hw.1.2.trans ho⟩,b⟩)
  exact hw.2.trans (le_of_not_ge b)

end PachSelection.BallSection
