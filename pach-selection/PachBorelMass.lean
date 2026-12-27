module

public import PachConstant

/-! # Mass of a limiting color

The complement of the limit is locally missed along the ultrafilter. Local
uniform approximation turns this into eventual avoidance of each compact
subset by the pullback colors. Inner regularity then recovers the mass, with
no measurability requirement on the approximating maps or colors. -/

@[expose] public section
namespace PachSelection

open MeasureTheory Filter Metric Set Topology

/-- A color of mass at least `c` persists as a closed color whose every
neighborhood is hit eventually along the same ultrafilter. -/
theorem exists_closed_limit_color {k : ℕ} (μ : Measure (PachPoint k)) [IsProbabilityMeasure μ]
    (u : Ultrafilter ℕ) (q : ℕ → PachPoint k → PachPoint k) (Y : ℕ → Set (PachPoint k)) (c : ℝ)
    (hq : ∀ R ε : ℝ, 0 < ε → ∀ᶠ j in (u : Filter ℕ),
      ∀ x ∈ closedBall 0 R, dist (q j x) x ≤ ε)
    (hY : ∀ j, ENNReal.ofReal c ≤ μ (q j ⁻¹' Y j)) :
    ∃ S : Set (PachPoint k), IsClosed S ∧ ENNReal.ofReal c ≤ μ S ∧
      ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ᶠ j in (u : Filter ℕ), (Y j ∩ V).Nonempty := by
  let S := {x : PachPoint k | ∀ V ∈ 𝓝 x, ∀ᶠ j in (u : Filter ℕ), (Y j ∩ V).Nonempty}
  have hmiss (x) (hx : x ∈ Sᶜ) : ∃ V ∈ 𝓝 x, ∀ᶠ j in (u : Filter ℕ), ¬ (Y j ∩ V).Nonempty := by
    change ¬ ∀ V ∈ 𝓝 x, ∀ᶠ j in (u : Filter ℕ), (Y j ∩ V).Nonempty at hx
    obtain ⟨V, hV⟩ := not_forall.mp hx
    obtain ⟨hv, hn⟩ := not_imp.mp hV
    exact ⟨V, hv, Ultrafilter.eventually_not.mpr hn⟩
  have hopen : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨V, hv, hn⟩ := hmiss x hx
    refine mem_of_superset (interior_mem_nhds.mpr hv) fun y hy hys => ?_
    exact Ultrafilter.eventually_not.mp hn (hys V (mem_interior_iff_mem_nhds.mp hy))
  have hav (K : Set (PachPoint k)) (hsub : K ⊆ Sᶜ) (hK : IsCompact K) :
      ∀ᶠ j in (u : Filter ℕ), ∀ x ∈ K, q j x ∉ Y j := by
    refine hK.induction_on (p := fun A => ∀ᶠ j in (u : Filter ℕ), ∀ x ∈ A, q j x ∉ Y j)
      (by simp) (fun _ _ h h' => h'.mono fun _ hj x hx => hj x (h hx)) ?_ ?_
    · intro A B hA hB
      filter_upwards [hA, hB] with j hj hj' x hx
      exact hx.elim (hj x) (hj' x)
    · intro x hx
      obtain ⟨V, hv, hn⟩ := hmiss x (hsub hx)
      obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hv
      refine ⟨ball x (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hε)), ?_⟩
      filter_upwards [hn, hq (ε / 2 + dist x 0) (ε / 2) (half_pos hε)] with j hj hqj y hy hYj
      have hy' : y ∈ closedBall 0 (ε / 2 + dist x 0) :=
        mem_closedBall.mpr ((dist_triangle y x 0).trans (add_le_add (mem_ball.mp hy).le le_rfl))
      refine hj ⟨q j y, hYj, he (mem_ball.mpr ?_)⟩
      exact (dist_triangle (q j y) y x).trans_lt
        ((add_lt_add_of_le_of_lt (hqj y hy') (mem_ball.mp hy)).trans_eq (add_halves ε))
  refine ⟨S, isOpen_compl_iff.mp hopen, ?_, fun _ hx => hx⟩
  have hc := (hY 0).trans (measure_mono (subset_univ _))
  apply ENNReal.le_of_add_le_add_left (measure_ne_top μ Sᶜ)
  rw [add_comm (μ Sᶜ) (μ S), measure_add_measure_compl (isOpen_compl_iff.mp hopen).measurableSet,
    add_comm]
  have hbound : μ Sᶜ ≤ μ univ - ENNReal.ofReal c := by
    rw [hopen.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hsub => iSup_le fun hK => ?_
    obtain ⟨j, hj⟩ := (hav K hsub hK).exists
    have hKc : ENNReal.ofReal c ≤ μ Kᶜ :=
      (hY j).trans (measure_mono fun x hx hmem => hj x hmem hx)
    rw [ENNReal.le_sub_iff_add_le_left ENNReal.ofReal_ne_top hc, add_comm]
    exact (add_le_add le_rfl hKc).trans_eq (measure_add_measure_compl hK.measurableSet)
  exact (ENNReal.le_sub_iff_add_le_left ENNReal.ofReal_ne_top hc).mp hbound

end PachSelection
