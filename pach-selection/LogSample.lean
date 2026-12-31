module

public import LogApex
public import PachConeResponse
public import PachUpperSample

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open Finset Real MeasureTheory Metric
variable {k : ℕ}

/-- At least one clipped cone in any common displacement misses the
    strict upper threshold. No compactness restrictions on its apex. -/
lemma one_corner (hk : 0 < k) (D : ConeFamily k) :
    ∃ i, volume.real (closedBall 0 1 ∩ D.cone i) ≤ ballKappa k * regularSolidAngle k := by
  by_contra! h
  let b := ballKappa k * regularSolidAngle k
  have pos : 0 < b := mul_pos (ballKappa_pos hk) (regularSolidAngle_pos hk)
  have lt : ∏ _ : Fin (k+1), b < ∏ i, ballConeVolume D.x i D.p := by
    exact prod_lt_prod_of_nonempty₀ (fun _ _ => pos) (fun i _ => h i) univ_nonempty
  rw [prod_const,card_univ,Fintype.card_fin] at lt
  have p := rpow_lt_rpow (pow_nonneg pos.le _) lt (by positivity : (0:ℝ) < (↑(k+1 : ℕ):ℝ)⁻¹)
  rw [pow_rpow_inv_natCast pos.le (Nat.succ_ne_zero k)] at p
  exact p.not_ge (theorem10 hk D.x D.p D.nondegenerate).1

lemma hull_obstruction (hk : 0 < k) (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k)
    (ball : ∀ i, ∀ z ∈ Y i, ‖z‖ ≤ 1)
    (common : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) → p ∈ convexHull ℝ (Set.range x)) :
    ∃ i, volume.real (convexHull ℝ (↑(Y i) : Set (PachPoint k))) ≤ ballKappa k * regularSolidAngle k := by
  by_contra! big
  have full (i) : (interior (convexHull ℝ (↑(Y i) : Set (PachPoint k)))).Nonempty := by
    by_contra empty
    have hz := (convex_convexHull ℝ (↑(Y i) : Set (PachPoint k))).addHaar_frontier volume
    rw [frontier,Set.not_nonempty_iff_eq_empty.mp empty,Set.sdiff_empty] at hz
    have h := (mul_pos (ballKappa_pos hk) (regularSolidAngle_pos hk)).trans (big i)
    rw [measureReal_def,measure_mono_null subset_closure hz,ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  obtain ⟨D,hD⟩ := enclose_hulls hk Y p full common
  obtain ⟨i,small⟩ := one_corner hk D
  have sub : (↑(Y i) : Set (PachPoint k)) ⊆ closedBall 0 1 := fun z hz => by
    simpa only [mem_closedBall,dist_zero_right] using ball i z hz
  refine (big i).not_ge ((measureReal_mono ?_ ?_).trans small)
  · exact Set.subset_inter (convexHull_min sub (convex_closedBall _ _)) (hD i)
  exact ((measure_mono Set.inter_subset_left).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

/-- A common finite point set suffices for all colors. -/
theorem sample (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Finset (PachPoint k), X.Nonempty ∧ (∀ z ∈ X, ‖z‖ ≤ 1) ∧
    ∀ (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k), (∀ i, Y i ⊆ X) →
      (∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) → p ∈ convexHull ℝ (Set.range x)) →
      ∃ i, ((Y i).card : ℝ) ≤ (regularSolidAngle k + ε) * X.card := by
  obtain ⟨X,hX,hball,hs⟩ := upper_sample hk he
  refine ⟨X,hX,hball,?_⟩
  intro Y p sub common
  obtain ⟨i,hi⟩ := hull_obstruction hk Y p (fun j z hz => hball z (sub j hz)) common
  have h := (hs _ (sub i)).trans hi
  rw [mul_comm (ballKappa k),mul_le_mul_iff_left₀ (ballKappa_pos hk),sub_le_iff_le_add,
    div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hX))] at h
  exact ⟨i,h⟩

end PachSelection.LogLift
