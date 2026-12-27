module

public import PachUpperBasis
public import PachUpperSupport
public import PachUpperRowBound
public import PachUpperSample

/-! # The upper bound for the finite Pach selection constant -/

@[expose] public section

namespace PachSelection

open MeasureTheory Finset

variable {k : ℕ}

/-- An arbitrary full-dimensional common-point selection in the unit ball
fits in the translated corners of a single nondegenerate simplex. -/
theorem corner_volume_bound (hk : 0 < k) (Y : Fin (k+1) → Finset (PachPoint k))
    (p : PachPoint k) (hball : ∀ i, ∀ z ∈ Y i, ‖z‖ ≤ 1)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) →
      p ∈ convexHull ℝ (Set.range x)) {b : ℝ} (hb : 0 < b)
    (hvol : ∀ i, b * ballKappa k ≤ volume.real (convexHull ℝ (↑(Y i) : Set (PachPoint k)))) :
    b ≤ √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) := by
  have hK := ballKappa_pos hk
  have hfull (i) : (interior (convexHull ℝ (↑(Y i) : Set (PachPoint k)))).Nonempty := by
    by_contra hempty
    have he := Set.not_nonempty_iff_eq_empty.mp hempty
    have hz := (convex_convexHull ℝ (↑(Y i) : Set (PachPoint k))).addHaar_frontier volume
    rw [frontier, he, Set.sdiff_empty] at hz
    have hzero := measure_mono_null subset_closure hz
    have hi := hvol i
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hi
    exact (mul_pos hb hK).not_ge hi
  obtain ⟨a, ha, hli, hs⟩ := rainbow_corner_frame hk Y p hfull hp
  obtain ⟨x, hx, hw⟩ := upper_cone_basis hk a ha hli
  apply le_of_ballConeVolume hk x p hx
  intro i
  unfold ballConeVolume
  refine (le_div_iff₀ hK).mpr ((hvol i).trans (measureReal_mono ?_ ?_))
  · intro z hz
    have hsub : (↑(Y i) : Set (PachPoint k)) ⊆ Metric.closedBall 0 1 := by
      intro y hy
      simpa [Metric.mem_closedBall] using hball i y hy
    refine ⟨convexHull_min hsub (convex_closedBall _ _) hz, hw i p z ?_⟩
    intro j hj
    exact convexHull_min (s := (↑(Y i) : Set (PachPoint k)))
      (t := {y | a j p ≤ a j y}) (fun _ hy => hs j i hj.symm _ hy)
      (convex_halfSpace_ge (a j).isLinear _) hz
  · exact (measure_mono Set.inter_subset_left).trans_lt
      (isCompact_closedBall (0 : PachPoint k) 1).measure_lt_top |>.ne

/-- The actual guaranteed fraction is bounded by the normalized upper
volume, with no auxiliary selection bounds, separation or sampling hypotheses. -/
theorem selectionConstant_upper (hk : 0 < k) :
    selectionConstant k ≤ √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) := by
  let U := √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
    ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)
  have hK := ballKappa_pos hk
  have hu : 0 ≤ U := by unfold U; positivity
  refine selectionConstant_le hu ?_
  intro c hc h
  by_contra! hlt
  change U < c at hlt
  let ε := (c-U)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨X, hX, hball, hs⟩ := upper_sample hk he
  obtain ⟨Y, p, hY, hp⟩ := h X.card (card_pos.mpr hX) (fun _ => X) (fun _ => rfl)
  have hn : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have hb : 0 < c - ε := by unfold ε; linarith
  have hm : c - ε ≤ U := by
    apply corner_volume_bound hk Y p (fun i z hz => hball z ((hY i).1 hz)) hp hb
    intro i
    exact (mul_le_mul_of_nonneg_right
      (sub_le_sub ((le_div_iff₀ hn).mpr (hY i).2) (le_refl ε)) hK.le).trans (hs (Y i) (hY i).1)
  unfold ε at hm
  linarith

end PachSelection
