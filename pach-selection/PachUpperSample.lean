module

public import PachConstant

/-! # Uniform finite sampling for convex hulls in the unit ball -/

@[expose] public section

namespace PachSelection

open MeasureTheory Metric Set Finset

variable {k : ℕ}

/-- The last visits to `S` along the forward arithmetic progressions of step `w`. -/
private def lastVisits (S : Set (PachPoint k)) (w : PachPoint k) : Set (PachPoint k) :=
  S ∩ ⋂ n : ℕ, (fun x => x + (n + 1) • w) ⁻¹' Sᶜ

private theorem measurable_lastVisits {S : Set (PachPoint k)} (hS : MeasurableSet S)
    (w : PachPoint k) : MeasurableSet (lastVisits S w) :=
  hS.inter (MeasurableSet.iInter fun _ => hS.compl.preimage (by fun_prop))

private theorem lastVisits_bound {S : Set (PachPoint k)} (hS : MeasurableSet S)
    (hB : S ⊆ closedBall 0 1) (w : PachPoint k) {m : ℕ} (hm : (m : ℝ) * ‖w‖ ≤ 1) :
    (m : ℝ) * volume.real (lastVisits S w) ≤ volume.real (closedBall (0 : PachPoint k) 2) := by
  let T (i : ℕ) := (fun x => x + i • w) ⁻¹' lastVisits S w
  have hT (i : ℕ) : MeasurableSet (T i) := (measurable_lastVisits hS w).preimage (by fun_prop)
  have hdis {i j : ℕ} (hij : i < j) : Disjoint (T i) (T j) := by
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have hx := Set.mem_iInter.mp hi.2 (j - i - 1)
    change x + i • w + (j - i - 1 + 1) • w ∉ S at hx
    rw [add_assoc, ← add_smul, show i + (j - i - 1 + 1) = j by omega] at hx
    exact hx hj.1
  have hd : (↑(range m) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim hdis fun e => (hdis e).symm
  have hsub : (⋃ i ∈ range m, T i) ⊆ closedBall (0 : PachPoint k) 2 := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
    have hx' := hB hx.1
    rw [mem_closedBall, dist_zero_right] at hx' ⊢
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
    have hw : ‖i • w‖ ≤ 1 :=
      norm_nsmul_le.trans ((mul_le_mul_of_nonneg_right hi' (norm_nonneg w)).trans hm)
    calc
      ‖x‖ = ‖x + i • w - i • w‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + i • w‖ + ‖i • w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have h := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun i _ => hT i)
    (fun i hi => (measure_mono (Set.subset_iUnion₂ i hi)).trans_lt
      ((measure_mono hsub).trans_lt measure_closedBall_lt_top) |>.ne)] at h
  simpa only [T, measureReal_def, measure_preimage_add_right, sum_const, card_range,
    nsmul_eq_mul] using h

/-- An exterior point has an outward unit normal. -/
private theorem outward_unit {K : Set (PachPoint k)} (hc : IsClosed K) (hv : Convex ℝ K)
    (hne : K.Nonempty) {x : PachPoint k} (hx : x ∉ K) :
    ∃ u : PachPoint k, ‖u‖ = 1 ∧ ∀ y ∈ K, inner ℝ u (y - x) ≤ 0 := by
  obtain ⟨z, hz, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x
  have hp : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  refine ⟨‖x - z‖⁻¹ • (x - z), ?_, fun y hy => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · have h := (norm_eq_iInf_iff_real_inner_le_zero hv hz).mp he y hy
    rw [real_inner_smul_left, show y - x = (y - z) - (x - z) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h.trans (sq_nonneg _)))

/-- A step within half a unit of the outward normal leaves the thin neighborhood. -/
private theorem lastVisit_of_outward {S K : Set (PachPoint k)} {r : ℝ} (hr : 0 < r)
    (hnear : ∀ x ∈ S, ∃ y ∈ K, dist x y < r / 2)
    {x u v : PachPoint k} (hx : x ∈ S) (hu : ‖u‖ = 1)
    (hn : ∀ y ∈ K, inner ℝ u (y - x) ≤ 0) (hv : dist u v < 1 / 2) :
    x ∈ lastVisits S (r • v) := by
  have hd := real_inner_le_norm u (u - v)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, ← dist_eq_norm] at hd
  have hstep : r / 2 ≤ inner ℝ u (r • v) := by
    rw [real_inner_smul_right, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  refine ⟨hx, Set.mem_iInter.mpr fun n => ?_⟩
  change x + (n + 1) • (r • v) ∉ S
  intro h
  obtain ⟨y, hy, hxy⟩ := hnear _ h
  rw [dist_eq_norm] at hxy
  have hbound := real_inner_le_norm u (x + (n + 1) • (r • v) - y)
  rw [hu, one_mul, show x + (n + 1) • (r • v) - y =
    (n + 1) • (r • v) - (y - x) by abel, inner_sub_right,
    ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right, Nat.cast_add, Nat.cast_one] at hbound
  rw [show x + (n + 1) • (r • v) - y = (n + 1) • (r • v) - (y - x) by abel,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one] at hxy
  have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    ((half_pos hr).le.trans hstep)
  linarith [hn y hy]

/-- Uniform outer approximation inside the ball, without regularity assumptions
on the shape or dimension of the convex set. -/
private theorem outer_approx (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S K : Set (PachPoint k), MeasurableSet S → S ⊆ closedBall 0 1 →
      IsCompact K → Convex ℝ K → (∀ x ∈ S, ∃ y ∈ K, dist x y < δ) →
      volume.real S ≤ volume.real K + η := by
  classical
  obtain ⟨D, hD, hf, hcov⟩ := (isCompact_closedBall (0 : PachPoint k) 1).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨V, rfl⟩ := hf.exists_finset_coe
  let C := volume.real (closedBall (0 : PachPoint k) 2)
  obtain ⟨m, hm⟩ := exists_nat_gt ((V.card : ℝ) * C / η)
  have hC : 0 ≤ C := measureReal_nonneg
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  let r := (m : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hm'
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro S K hS hB hK hv hnear
  let F (v : PachPoint k) := lastVisits S (r • v)
  have hsub : S ⊆ K ∪ ⋃ v ∈ V, F v := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl h
    obtain ⟨y, hy, _⟩ := hnear x hx
    obtain ⟨u, hu, hn⟩ := outward_unit hK.isClosed hv ⟨y, hy⟩ h
    obtain ⟨v, hv', huv⟩ := Set.mem_iUnion₂.mp (hcov (show u ∈ closedBall 0 1 by
      rw [mem_closedBall, dist_zero_right, hu]))
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, hv', lastVisit_of_outward hr hnear hx hu hn huv⟩)
  have hfin : volume (⋃ v ∈ V, F v) < ⊤ :=
    (measure_mono (show (⋃ v ∈ V, F v) ⊆ closedBall 0 1 from by
      intro x hx
      obtain ⟨v, _, hx⟩ := Set.mem_iUnion₂.mp hx
      exact hB hx.1)).trans_lt measure_closedBall_lt_top
  refine (measureReal_mono hsub (measure_union_lt_top hK.measure_lt_top hfin).ne).trans
    ((measureReal_union_le _ _).trans (add_le_add_right
      ((measureReal_biUnion_finset_le V F).trans ?_) _))
  apply le_of_mul_le_mul_left _ hm'
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _v ∈ V, C := by
      refine Finset.sum_le_sum fun v hv' => lastVisits_bound hS hB _ ?_
      have hn := hD hv'
      rw [mem_closedBall, dist_zero_right] at hn
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc,
        show (m : ℝ) * r = 1 from mul_inv_cancel₀ hm'.ne', one_mul]
      exact hn
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul] using ((div_lt_iff₀ hη).mp hm).le

private theorem ball_partition (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (C : Fin n → Set (PachPoint k)), (∀ i, MeasurableSet (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = closedBall 0 1 ∧
      ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y < δ := by
  classical
  obtain ⟨D, _, hf, hcov⟩ := (isCompact_closedBall (0 : PachPoint k) 1).finite_cover_balls
    (half_pos hδ)
  let := hf.fintype
  let e := Fintype.equivFin D
  let B (i : Fin (Fintype.card D)) :=
    closedBall (0 : PachPoint k) 1 ∩ ball (e.symm i).val (δ / 2)
  have hB (i) : MeasurableSet (B i) :=
    isClosed_closedBall.measurableSet.inter isOpen_ball.measurableSet
  refine ⟨_, disjointed B, fun i => disjointedRec
    (fun _ _ h => MeasurableSet.diff h (hB _)) (hB i), disjoint_disjointed B, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) fun x hx => ?_
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨v, hv⟩, hx, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hxv
  · intro i x hx y hy
    have hx' := mem_ball.mp (disjointed_subset B i hx).2
    have hy' := mem_ball.mp (disjointed_subset B i hy).2
    exact (dist_triangle_right x y _).trans_lt (by linarith)

private theorem choose_cell_points (hk : 0 < k) (N : ℕ) (C : Set (PachPoint k)) :
    ∃ F : Finset (PachPoint k), ↑F ⊆ C ∧ F.card = ⌊(N : ℝ) * volume.real C⌋₊ := by
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rcases C.finite_or_infinite with h | h
  · exact ⟨∅, by simp, by simp [measureReal_def, h.measure_zero volume]⟩
  · exact h.exists_subset_card_eq _

/-- Rounding down costs at most `η` in mass after renormalizing the sample. -/
private theorem rounded_ratio {x y N m κ H η : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hN : 0 < N) (hη : 0 < η) (hsize : N * κ ≤ x + m)
    (hY : y ≤ N * H) (herr : m ≤ N * η) : y / x * κ ≤ H + η := by
  apply le_of_mul_le_mul_left _ hN
  calc
    N * (y / x * κ) = y / x * (N * κ) := by ring
    _ ≤ y / x * (x + N * η) := mul_le_mul_of_nonneg_left
      (hsize.trans (by gcongr)) (div_nonneg hy hx.le)
    _ = y + y / x * (N * η) := by rw [mul_add, div_mul_cancel₀ _ hx.ne']
    _ ≤ N * (H + η) := by
      rw [mul_add]
      exact add_le_add hY (mul_le_of_le_one_left (by positivity) ((div_le_one hx).mpr hyx))

/-- A finite set in the unit ball whose empirical measure is bounded above on
every subset by the normalized volume of its convex hull plus `ε`. -/
theorem upper_sample (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset (PachPoint k), X.Nonempty ∧ (∀ x ∈ X, ‖x‖ ≤ 1) ∧
      ∀ Y : Finset (PachPoint k), Y ⊆ X →
        ((Y.card : ℝ) / X.card - ε) * ballKappa k ≤
          volume.real (convexHull ℝ (↑Y : Set (PachPoint k))) := by
  classical
  have hκ := ballKappa_pos hk
  let η := ε * ballKappa k / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, houter⟩ := outer_approx k hη
  obtain ⟨n, C, hC, hd, hcover, hdiam⟩ := ball_partition k hδ
  have hB (i) : C i ⊆ closedBall 0 1 := hcover ▸ Set.subset_iUnion C i
  have hfin (i) : volume (C i) ≠ ⊤ :=
    ((measure_mono (hB i)).trans_lt measure_closedBall_lt_top).ne
  have hmin := lt_min hη hκ
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / min η (ballKappa k))
  have hNp : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hsmall := (div_lt_iff₀ hmin).mp hN
  choose F hFC hcard using fun i => choose_cell_points hk N (C i)
  have hdF : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hd hij) (hFC i hi) (hFC j hj)
  let X := univ.biUnion F
  have hsize : N * ballKappa k ≤ (X.card : ℝ) + n := by
    have hvol : ballKappa k = ∑ i, volume.real (C i) := by
      change volume.real (closedBall (0 : PachPoint k) 1) = _
      rw [← hcover, measureReal_iUnion_fintype hd hC hfin]
    have hsum := Finset.sum_le_sum (s := univ) fun (i : Fin n) _ =>
      (Nat.lt_floor_add_one ((N : ℝ) * volume.real (C i))).le
    unfold X
    rw [hvol, Finset.mul_sum, Finset.card_biUnion (hdF.set_pairwise _), Nat.cast_sum]
    simpa only [hcard, Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using hsum
  have hXp : 0 < (X.card : ℝ) := by
    have h := hsmall.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hNp.le)
    linarith
  refine ⟨X, Finset.card_pos.mp (by exact_mod_cast hXp), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    simpa only [mem_closedBall, dist_zero_right] using hB i (hFC i hi)
  intro Y hYX
  let I := univ.filter fun i => ∃ y ∈ Y, y ∈ C i
  let S := ⋃ i ∈ I, C i
  have hYS : Y ⊆ I.biUnion F := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp (hYX hy)
    exact Finset.mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, y, hy, hFC i hyi⟩, hyi⟩
  have hY : (Y.card : ℝ) ≤ N * volume.real S := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hYS)).trans ?_
    unfold S
    rw [Finset.card_biUnion (hdF.set_pairwise _), Nat.cast_sum,
      measureReal_biUnion_finset (hd.set_pairwise _) (fun i _ => hC i) (fun i _ => hfin i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard]
    exact Nat.floor_le (mul_nonneg hNp.le measureReal_nonneg)
  have hvol : volume.real S ≤ volume.real (convexHull ℝ (↑Y : Set (PachPoint k))) + η := by
    refine houter S _ (MeasurableSet.biUnion I.finite_toSet.countable fun i _ => hC i)
      (Set.iUnion₂_subset fun i _ => hB i) (Y.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _) ?_
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨y, hy, hyi⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨y, subset_convexHull ℝ _ hy, hdiam i x hxi y hyi⟩
  have hratio := rounded_ratio hXp (Nat.cast_nonneg Y.card)
    (Nat.cast_le.mpr (Finset.card_le_card hYX)) hNp hη hsize hY
    (hsmall.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hNp.le))
  unfold η at hratio hvol
  linarith

end PachSelection
