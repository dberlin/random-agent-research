module

public import BallMirror

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection PolarComparison MeasureTheory Metric Submodule Module
open scoped Pointwise
variable {m : ℕ}

lemma compact (v : Tuple m) : IsCompact (simplex v) := by
  rw [simplex_hull]
  exact (Set.finite_range _).isCompact_convexHull ℝ

lemma convex (v : Tuple m) : Convex ℝ (simplex v) := by
  rw [simplex_hull]
  exact convex_convexHull _ _

lemma steiner_inside (W : Submodule ℝ (V m)) (r : ℝ) :
    steiner W (closedBall 0 r) ⊆ closedBall 0 r := by
  rintro x ⟨d,hd,hx,hy⟩
  have hz : x-d ∈ closedBall (0:V m) r := by
    rw [mem_closedBall,dist_zero_right] at hy ⊢
    rw [← Wᗮ.reflection.norm_map (x-d),map_sub,
      reflection_mem_subspace_orthogonal_precomplement_eq_neg hd,sub_neg_eq_add]
    exact hy
  have t := convex_closedBall (0:V m) r hx hz (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [show (1/2:ℝ) • (x+d)+(1/2:ℝ) • (x-d) = x by module] at t

lemma mirror_ae (v : Tuple m) (i j : Fin (m+1)) (ne : v i ≠ v j) :
    simplex (mirror v i j) =ᵐ[volume] steiner (line v i j) (simplex v) := by
  have he := steiner_volume (line v i j) (finrank_span_singleton (sub_ne_zero.mpr ne))
    (compact v) (convex v)
  refine ae_eq_of_subset_of_measure_ge (contained v i j) ?_
    (compact _).measurableSet.nullMeasurableSet (by rw [he]; exact (compact v).measure_lt_top.ne)
  rw [he]
  exact (ENNReal.toReal_le_toReal (compact v).measure_lt_top.ne
    (compact _).measure_lt_top.ne).mp (mirror_area v i j ne).ge

lemma mirror_overlap (v : Tuple m) (i j : Fin (m+1)) (ne : v i ≠ v j) (r : ℝ) :
    captured r v ≤ captured r (mirror v i j) := by
  unfold captured
  let W := line v i j
  rw [← steiner_volume W (finrank_span_singleton (sub_ne_zero.mpr ne))
    ((compact v).inter_left isClosed_closedBall) ((convex_closedBall _ _).inter (convex v))]
  apply measure_mono_ae
  filter_upwards [mirror_ae v i j ne] with x hx
  intro h
  exact ⟨steiner_inside W r (steiner_mono W Set.inter_subset_left h),
    hx.mpr (steiner_mono W Set.inter_subset_right h)⟩

end PachSelection.BallSection
