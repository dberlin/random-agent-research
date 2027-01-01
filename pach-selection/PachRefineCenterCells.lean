module

public import PachRefineCenterCore

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp Metric MeasureTheory Module
open scoped Pointwise
variable {d : ℕ} {Ω : Type} (X : Ω → Fin d → ℝ) (r : ℝ) (S : Finset Ω)
local notation "E" => EuclideanSpace ℝ (Fin d)

def cell (t : Finset Ω) : Set E :=
  {x | x ∈ halo X r S ∧ ∀ j, j ∈ t ↔ j ∈ S ∧ x ∈ closedBall (toLp 2 (X j)) r}

lemma cell_radius {t : Finset Ω} {x : E} (hx : x ∈ cell X r S t) {j : Ω} (hj : j ∈ t) :
    ‖toLp 2 (X j)-x‖ ≤ r := by
  have h := ((hx.2 j).mp hj).2
  rwa [mem_closedBall,dist_comm,dist_eq_norm] at h

lemma cell_bound (t : Finset Ω) : volume (cell X r S t) ≠ ⊤ :=
  ((measure_mono (show cell X r S t ⊆ halo X r S from fun _ h => h.1)).trans_lt
    (compact_halo X r S).measure_lt_top).ne

lemma cells_disjoint (B : Finset (Finset Ω)) : (B : Set (Finset Ω)).PairwiseDisjoint (cell X r S) := by
  intro t _ u _ ne
  exact Set.disjoint_left.mpr fun _ ht hu => ne (Finset.ext fun j => (ht.2 j).trans (hu.2 j).symm)

variable [Fintype Ω]

lemma cell_meas (t : Finset Ω) : MeasurableSet (cell X r S t) := by
  have e : cell X r S t = halo X r S ∩ ⋂ j : Ω, {x : E | j ∈ t ↔ j ∈ S ∧ x ∈ closedBall (toLp 2 (X j)) r} := by
    ext x
    simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [e]
  refine (compact_halo X r S).measurableSet.inter (MeasurableSet.iInter fun j => ?_)
  have q : MeasurableSet {x : E | j ∈ S ∧ x ∈ closedBall (toLp 2 (X j)) r} := by
    by_cases hs : j ∈ S
    · simp only [hs,true_and]
      exact measurableSet_closedBall
    simp [hs]
  by_cases ht : j ∈ t
  · simp only [ht,true_iff]
    exact q
  simp only [ht,false_iff]
  exact q.compl

lemma cells_volume (B : Finset (Finset Ω)) :
    (∑ t ∈ B, volume.real (cell X r S t)) = volume.real (⋃ t ∈ B, cell X r S t) :=
  (measureReal_biUnion_finset (cells_disjoint X r S B) (fun t _ => cell_meas X r S t)
    (fun t _ => cell_bound X r S t)).symm

lemma cells_le (B : Finset (Finset Ω)) : (∑ t ∈ B, volume.real (cell X r S t)) ≤ size X r S := by
  rw [cells_volume]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ _ h => h.1) (compact_halo X r S).measure_lt_top.ne

variable [DecidableEq Ω]

lemma cells_ball (j : Ω) (hj : j ∈ S) :
    (⋃ t ∈ (univ : Finset (Finset Ω)).filter (fun t => j ∈ t), cell X r S t) =
      closedBall (toLp 2 (X j)) r := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun t ht x hx => ?_
    exact ((hx.2 j).mp (mem_filter.mp ht).2).2
  intro x hx
  classical
  let t := S.filter (fun k => x ∈ closedBall (toLp 2 (X k)) r)
  have mem : t ∈ (univ : Finset (Finset Ω)).filter (fun u => j ∈ u) :=
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hj,hx⟩⟩
  refine Set.mem_iUnion₂.mpr ⟨t,mem,?_,fun _ => mem_filter⟩
  refine ⟨toLp 2 (X j),mem_capHull hj,x-toLp 2 (X j),?_,by abel⟩
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
  exact hx

lemma balls_volume (hr : 0 ≤ r) (j : Ω) (hj : j ∈ S) :
    (∑ t ∈ (univ : Finset (Finset Ω)).filter (fun t => j ∈ t), volume.real (cell X r S t)) =
      ballKappa d * r^d := by
  rw [cells_volume,cells_ball X r S j hj]
  have center : volume.real (closedBall (toLp 2 (X j)) r) = volume.real (closedBall (0:E) r) := by
    rw [Measure.addHaar_real_closedBall volume _ hr,Measure.addHaar_real_closedBall volume _ hr]
  rw [center,volume_real_closedBall_eq_kappa _ hr,finrank_euclideanSpace_fin]

end PachSelection.Refine
