module

public import PachBorelHull
public import PachFinite

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Filter Metric Topology
variable {k : ℕ} {c : ℝ}
local notation "ι" => Fin (k+1)

/-- The index sets are fixed on one ultrafilter, simultaneously for all
colors. Each retained index only needs a nearby admissible representative;
representatives for distinct indices need not be distinct. -/
theorem limit_indexed_selection {η : ι → Type} [∀ i, Fintype (η i)] [∀ i, Nonempty (η i)]
    (P : ∀ i, η i → ℝ) (x : ∀ i, η i → PachPoint k) (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (T : ∀ i, Finset (η i)) (Y : ι → Set (PachPoint k)) (z : PachPoint k),
      (∀ i, c ≤ ∑ j ∈ T i, P i j) ∧
      (∀ i, ∀ j ∈ T i, ∃ y ∈ Y i, dist y (x i j) < ε) ∧
      ∀ y : ι → PachPoint k, (∀ i, y i ∈ Y i) → z ∈ convexHull ℝ (Set.range y)) :
    ∃ (T : ∀ i, Finset (η i)) (z : PachPoint k), (∀ i, c ≤ ∑ j ∈ T i, P i j) ∧
      ∀ J : ∀ i, η i, (∀ i, J i ∈ T i) → z ∈ convexHull ℝ (Set.range fun i => x i (J i)) := by
  classical
  let δ (m : ℕ) := 1/((m:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T Y z hmass hhit hz using fun m => h (δ m) (by unfold δ; positivity)
  let R := ∑ i, ∑ j, ‖x i j‖
  have hr (i : ι) (j : η i) : ‖x i j‖ ≤ R :=
    (single_le_sum (f := fun j => ‖x i j‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, ‖x i j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
        (mem_univ i))
  have hb : ∀ᶠ m in atTop, z m ∈ closedBall 0 (R+1) := by
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with m hm
    have hn (i : ι) : (T m i).Nonempty := by
      by_contra he
      have h' := hmass m i
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h'
      exact hc.not_ge h'
    choose j hj using hn
    choose y hy hdist using fun i => hhit m i (j i) (hj i)
    apply convexHull_min _ (convex_closedBall (0 : PachPoint k) (R+1)) (hz m y hy)
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall]
    exact (dist_triangle_right _ _ (x i (j i))).trans (by
      rw [dist_zero_left,add_comm]; exact add_le_add (hr _ _) ((hdist i).trans hm).le)
  obtain ⟨u,p,hu,hp⟩ := exists_limit_hull z Y hb hz
  obtain ⟨S,hS⟩ : ∃ S, ∀ᶠ m in (u : Filter ℕ), T m = S :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun m => ⟨T m,rfl⟩)
  obtain ⟨m,hm⟩ := hS.exists
  refine ⟨S,p,hm ▸ hmass m,?_⟩
  intro J hJ
  apply hp
  intro i V hV
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hS,(ht.eventually (gt_mem_nhds hε)).filter_mono hu] with l hl hδ
  obtain ⟨y,hy,hd⟩ := hhit l i (J i) (by rw [hl]; exact hJ i)
  exact ⟨y,hy,hsub (mem_ball.mpr (hd.trans hδ))⟩

end PachSelection
