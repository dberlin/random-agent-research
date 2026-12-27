module

public import PachConstant

/-! Finite measurable discretization and simultaneous tightness for the Borel lower bound. -/

@[expose] public section
namespace PachSelection

open Filter Metric MeasureTheory
open scoped Topology

variable {k : ℕ}

/-- Give each new center priority on its open ball. Outside the union the
initial value zero is harmless, and the range remains finite globally. -/
private theorem grid_cover (s : Set (PachPoint k)) (hs : s.Finite) (δ : ℝ) :
    ∃ q : PachPoint k → PachPoint k, Measurable q ∧ (Set.range q).Finite ∧
      ∀ x, (∃ y ∈ s, x ∈ ball y δ) → dist (q x) x < δ := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, measurable_const, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨q, hq, hf, hdist⟩ := ih
    refine ⟨fun x => if x ∈ ball a δ then a else q x,
      Measurable.ite isOpen_ball.measurableSet measurable_const hq, ?_, ?_⟩
    · refine (hf.insert a).subset ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      split
      · exact Set.mem_insert _ _
      · exact Or.inr ⟨x, rfl⟩
    · rintro x ⟨y, hy, hxy⟩
      dsimp only
      split
      · next h => rw [dist_comm]; exact mem_ball.mp h
      · next h =>
          rcases hy with rfl | hy
          · exact (h hxy).elim
          · exact hdist x ⟨y, hy, hxy⟩

/-- A single sequence, independent of the measures, converges uniformly to the
identity on every fixed closed ball. -/
theorem exists_finite_grid (k : ℕ) :
    ∃ q : ℕ → PachPoint k → PachPoint k, (∀ j, Measurable (q j)) ∧
      (∀ j, (Set.range (q j)).Finite) ∧ ∀ R : ℝ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j : ℕ in atTop, ∀ x ∈ closedBall 0 R, dist (q j x) x ≤ ε := by
  have grid (j : ℕ) : ∃ q : PachPoint k → PachPoint k, Measurable q ∧
      (Set.range q).Finite ∧ ∀ x ∈ closedBall 0 (j : ℝ), dist (q x) x < 1 / ((j : ℝ) + 1) := by
    obtain ⟨s, _, hs, hcover⟩ := (isCompact_closedBall (0 : PachPoint k) (j : ℝ)).finite_cover_balls
      (show 0 < 1 / ((j : ℝ) + 1) by positivity)
    obtain ⟨q, hq, hf, hdist⟩ := grid_cover s hs (1 / ((j : ℝ) + 1))
    refine ⟨q, hq, hf, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact hdist x ⟨y, hy, hxy⟩
  choose q hq hf hdist using grid
  refine ⟨q, hq, hf, fun R ε hε => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with j hj he
  exact fun x hx => (hdist j x (closedBall_subset_closedBall hj hx)).le.trans (le_of_lt he)

/-- The same positive truncation radius works for every color. -/
theorem exists_common_ball (μ : Fin (k + 1) → Measure (PachPoint k))
    [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, μ i (closedBall 0 R)ᶜ < ENNReal.ofReal c := by
  have h : ∀ᶠ R : ℝ in atTop, ∀ i, μ i (closedBall 0 R)ᶜ < ENNReal.ofReal c := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun R : ℝ => μ i (closedBall 0 R)ᶜ) atTop (𝓝 0) := by
      simpa using tendsto_measure_compl_closedBall_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := μ i)) 0
    exact ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc))
  exact ((eventually_gt_atTop 0).and h).exists

end PachSelection
end
