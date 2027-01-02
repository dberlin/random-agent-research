module

public import SupportingPlane
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-! A cap cover with positive cosine bounds the weighted dual polytope.
Every linear objective has an optimum supported by a basis of tight sites. -/

namespace SphericalCovering

open Filter Module Set
open scoped RealInnerProductSpace Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {w : ι → ℝ} {z x d : E}

section Perturbation

variable [Finite ι]

/-- Only tight inequalities restrict the direction of a short feasible step. -/
private theorem eventually_dual_feasible (hz : ∀ i, ⟪z, v i⟫ ≤ w i)
    (hd : ∀ i, ⟪z, v i⟫ = w i → ⟪d, v i⟫ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ⟪z + t • d, v i⟫ ≤ w i := by
  refine eventually_all.mpr fun i => ?_
  rcases (hz i).eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_left, real_inner_smul_left, h]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hd i h))
  · have hc : Continuous (fun t : ℝ => ⟪z + t • d, v i⟫) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, ⟪z + t • d, v i⟫ < w i :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le

/-- First-order optimality tested on directions satisfying the tight inequalities. -/
theorem dual_direction_nonpos (hz : ∀ i, ⟪z, v i⟫ ≤ w i)
    (hmax : ∀ y : E, (∀ j, ⟪y, v j⟫ ≤ w j) → ⟪y, x⟫ ≤ ⟪z, x⟫)
    (hd : ∀ i, ⟪z, v i⟫ = w i → ⟪d, v i⟫ ≤ 0) : ⟪d, x⟫ ≤ 0 := by
  obtain ⟨t, ht, hfeas⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin) (eventually_dual_feasible hz hd)).exists
  have h := hmax _ hfeas
  rw [inner_add_left, real_inner_smul_left, add_le_iff_nonpos_right] at h
  exact nonpos_of_mul_nonpos_right h ht

/-- A farthest point on the maximizing face cannot admit two opposed feasible steps. -/
private theorem tight_span [FiniteDimensional ℝ E] (hz : ∀ i, ⟪z, v i⟫ ≤ w i)
    (hmax : ∀ y : E, (∀ j, ⟪y, v j⟫ ≤ w j) → ⟪y, x⟫ ≤ ⟪z, x⟫)
    (hfar : ∀ y : E, (∀ j, ⟪y, v j⟫ ≤ w j) → ⟪y, x⟫ = ⟪z, x⟫ → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) :
    Submodule.span ℝ (v '' {i | ⟪z, v i⟫ = w i}) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine (Submodule.eq_bot_iff _).mpr fun d hd => ?_
  have horth (i : ι) (h : ⟪z, v i⟫ = w i) : ⟪d, v i⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hd _ (Submodule.subset_span ⟨i, h, rfl⟩)
  have hp := eventually_dual_feasible (d := d) hz fun i h => (horth i h).le
  have hm := eventually_dual_feasible (d := -d) hz fun i h => by
    rw [inner_neg_left, horth i h, neg_zero]
  obtain ⟨t, ht, h₁, h₂⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin) (hp.and hm)).exists
  rw [smul_neg, ← sub_eq_add_neg] at h₂
  have he : ⟪t • d, x⟫ = 0 := by
    have h₁' := hmax _ h₁
    have h₂' := hmax _ h₂
    rw [inner_add_left] at h₁'
    rw [inner_sub_left] at h₂'
    linarith
  have h₁' := hfar _ h₁ (by rw [inner_add_left, he, add_zero])
  have h₂' := hfar _ h₂ (by rw [inner_sub_left, he, sub_zero])
  by_contra hne
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ht.ne' hne))
  linarith only [h₁', h₂', hpos, parallelogram_law_with_norm ℝ z (t • d)]

end Perturbation

variable [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι] {r : ℝ} {n : ℕ}

/-- The cap support bound controls the entire dual feasible set even for unequal weights. -/
theorem UnitCapCover.isCompact_dual (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) (w : ι → ℝ) : IsCompact {y : E | ∀ i, ⟪y, v i⟫ ≤ w i} := by
  let := FiniteDimensional.proper_real E
  obtain ⟨M, hM⟩ := (Set.finite_range w).bddAbove
  refine (isCompact_closedBall (0 : E) (M / Real.cos r)).of_isClosed_subset ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_id.inner continuous_const)
      continuous_const
  · intro y hy
    obtain ⟨i, hi⟩ := hc.support hr y
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos, mul_comm]
    exact hi.trans ((hy i).trans (hM (mem_range_self i)))

/-- Maximize the objective, then the squared norm on its maximizing face.
The tight sites at the resulting optimum span the whole ambient space. -/
theorem exists_spanning_optimizer (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (x : E) :
    ∃ z : E, (∀ i, ⟪z, v i⟫ ≤ w i) ∧
      (∀ y : E, (∀ i, ⟪y, v i⟫ ≤ w i) → ⟪y, x⟫ ≤ ⟪z, x⟫) ∧
      Submodule.span ℝ (v '' {i | ⟪z, v i⟫ = w i}) = ⊤ := by
  have hk := hc.isCompact_dual hr hpos w
  have hzero : ∀ i, ⟪(0 : E), v i⟫ ≤ w i := fun i => by simpa using (hw i).le
  have hobj : Continuous (fun y : E => ⟪y, x⟫) := continuous_id.inner continuous_const
  obtain ⟨p, hp, hmax⟩ := hk.exists_isMaxOn ⟨0, hzero⟩ hobj.continuousOn
  have hf := hk.inter_right (isClosed_eq hobj (continuous_const (y := ⟪p, x⟫)))
  have hsq : Continuous (fun y : E => ‖y‖ ^ 2) := continuous_norm.pow 2
  obtain ⟨z, ⟨hz, he⟩, hfar⟩ := hf.exists_isMaxOn ⟨p, hp, rfl⟩ hsq.continuousOn
  change ⟪z, x⟫ = ⟪p, x⟫ at he
  have hopt : ∀ y : E, (∀ i, ⟪y, v i⟫ ≤ w i) → ⟪y, x⟫ ≤ ⟪z, x⟫ :=
    fun _ hy => (hmax hy).trans_eq he.symm
  exact ⟨z, hz, hopt, tight_span hz hopt fun _ hy h => hfar ⟨hy, h.trans he⟩⟩

/-- A weighted dual optimum with a basis chosen among its tight sites. -/
theorem exists_tight_basis (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) (hn : finrank ℝ E = n) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (x : E) :
    ∃ (z : E) (f : Fin n → ι) (b : Basis (Fin n) ℝ E),
      (∀ i, b i = v (f i)) ∧ (∀ j, ⟪z, v j⟫ ≤ w j) ∧ (∀ i, ⟪z, b i⟫ = w (f i)) ∧
      (∀ y : E, (∀ j, ⟪y, v j⟫ ≤ w j) → ⟪y, x⟫ ≤ ⟪z, x⟫) := by
  obtain ⟨z, hz, hmax, hspan⟩ := exists_spanning_optimizer hc hr hpos w hw x
  let a := Basis.ofSpan hspan.ge
  let b := a.reindex (a.indexEquiv (finBasisOfFinrankEq ℝ E hn))
  have hb : Set.range b ⊆ v '' {i | ⟪z, v i⟫ = w i} := by
    rw [show Set.range b = Set.range a from Basis.range_reindex _ _]
    exact Basis.ofSpan_subset hspan.ge
  have hex (i : Fin n) : ∃ j, b i = v j ∧ ⟪z, b i⟫ = w j := by
    obtain ⟨j, hj, he⟩ := hb (Set.mem_range_self i)
    exact ⟨j, he.symm, by rw [← he]; exact hj⟩
  choose f hf ht using hex
  exact ⟨z, f, b, hf, hz, ht, hmax⟩

end SphericalCovering
