module

public import PachChen

/-! # Brunn–Minkowski for the centered shift sections

The same simultaneous symmetrizations that bound the determinant also
compare the volumes of weighted sums to those of weighted sums of balls.
-/

@[expose] public section
namespace PachSelection

open Module Metric MeasureTheory Real Filter Topology Set
open scoped Pointwise InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {K L T : Set V} {a b : ℝ}

omit [MeasurableSpace V] [BorelSpace V] in
theorem steiner_weighted_sum (W : Submodule ℝ V) (K L : Set V) (a b : ℝ) :
    a • steiner W K + b • steiner W L ⊆ steiner W (a • K + b • L) := by
  rintro _ ⟨_, ⟨x, ⟨u, hu, h₁, h₂⟩, rfl⟩, _, ⟨y, ⟨v, hv, h₃, h₄⟩, rfl⟩, rfl⟩
  refine ⟨a • u + b • v, W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv),
    ⟨_, ⟨_, h₁, rfl⟩, _, ⟨_, h₃, rfl⟩, ?_⟩, ⟨_, ⟨_, h₂, rfl⟩, _, ⟨_, h₄, rfl⟩, ?_⟩⟩
  · dsimp only
    rw [smul_add, smul_add, add_add_add_comm]
  · dsimp only
    rw [smul_add, smul_add, map_add, map_smul, map_smul, add_add_add_comm]

private theorem brunn_centered (hd : 0 < finrank ℝ V)
    (hc : IsCompact K) (hc' : IsCompact L) (hf : Convex ℝ K) (hf' : Convex ℝ L)
    (hz : (0 : V) ∈ interior K) (hz' : (0 : V) ∈ interior L)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hK : ballKappa (finrank ℝ V) * u ^ finrank ℝ V ≤ volume.real K)
    (hL : ballKappa (finrank ℝ V) * v ^ finrank ℝ V ≤ volume.real L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ballKappa (finrank ℝ V) * (a * u + b * v) ^ finrank ℝ V ≤ volume.real (a • K + b • L) := by
  let P := fun A : Bool → Set V => IsCompact (A false) ∧ IsCompact (A true) ∧
    Convex ℝ (A false) ∧ Convex ℝ (A true) ∧
    volume (a • A false + b • A true) ≤ volume (a • K + b • L)
  have hstep : ∀ A y, y ≠ (0 : V) → P A → P (fun i => steiner (ℝ ∙ y) (A i)) := by
    rintro A y hy ⟨h₀, h₁, h₂, h₃, h₄⟩
    refine ⟨steiner_compact _ h₀, steiner_compact _ h₁, steiner_convex _ h₂, steiner_convex _ h₃,
      (measure_mono (steiner_weighted_sum _ _ _ _ _)).trans ?_⟩
    rw [steiner_volume _ (finrank_span_singleton hy) ((h₀.smul a).add (h₁.smul b))
      ((h₂.smul a).add (h₃.smul b))]
    exact h₄
  let A := fun i : Bool => if i then L else K
  let R := fun i : Bool => if i then v else u
  have hr (i) : 0 < R i := by cases i; exact hu; exact hv
  have hp : P A := ⟨hc, hc', hf, hf', le_rfl⟩
  let f := fun t : ℝ => ballKappa (finrank ℝ V) * (a * (t * u) + b * (t * v)) ^ finrank ℝ V
  have hlim : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt.tendsto
  suffices f 1 ≤ volume.real (a • K + b • L) by simpa only [f, one_mul] using this
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hpos
  obtain ⟨B, hB, hball⟩ := simultaneous_steiner_balls P hstep A hp
    (fun i => by cases i; exact hc; exact hc') (fun i => by cases i; exact hf; exact hf')
    (fun i => by cases i; exact hz; exact hz') hd R (fun i => t * R i) hr
    (fun i => mul_lt_of_lt_one_left (hr i) ht) (fun i => by cases i; exact hK; exact hL)
  have ht' : 0 ≤ t := le_of_lt hpos
  have he : a • closedBall (0 : V) (t * u) + b • closedBall (0 : V) (t * v) ⊆
      a • B false + b • B true := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hball false hw, rfl⟩, _, ⟨z, hball true hz, rfl⟩, rfl⟩
  rw [smul_closedBall _ _ (by positivity), smul_closedBall _ _ (by positivity),
    smul_zero, smul_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    closedBall_add_closedBall (by positivity) (by positivity), add_zero] at he
  have h := ENNReal.toReal_mono ((hc.smul a).add (hc'.smul b)).measure_lt_top.ne
    ((measure_mono he).trans hB.2.2.2.2)
  unfold f
  rw [← volume_real_closedBall_eq_kappa V (by positivity)]
  exact h

/-- The radius of a ball having the same volume. Only positive volumes
    are used in the concavity statement. -/
noncomputable def sectionRadius (K : Set V) : ℝ :=
  exp (log (volume.real K / ballKappa (finrank ℝ V)) / finrank ℝ V)

theorem sectionRadius_pos (K : Set V) : 0 < sectionRadius K := exp_pos _

theorem sectionRadius_volume (hd : 0 < finrank ℝ V) (h : 0 < volume.real K) :
    ballKappa (finrank ℝ V) * sectionRadius K ^ finrank ℝ V = volume.real K := by
  have hn : (0 : ℝ) < finrank ℝ V := Nat.cast_pos.mpr hd
  have hk := ballKappa_pos hd
  unfold sectionRadius
  rw [← exp_nat_mul, mul_div_cancel₀ _ hn.ne', exp_log (div_pos h hk), mul_div_cancel₀ _ hk.ne']

private theorem interior_nonempty_of_volume (hf : Convex ℝ K) (h : 0 < volume.real K) :
    (interior K).Nonempty := by
  by_contra hn
  have hsub : K ⊆ frontier K := by
    rw [frontier, Set.not_nonempty_iff_eq_empty.mp hn, sdiff_empty]
    exact subset_closure
  have he := measure_mono_null hsub (hf.addHaar_frontier volume)
  simp only [measureReal_def, he, ENNReal.toReal_zero, lt_self_iff_false] at h

/-- Weighted Brunn–Minkowski with an arbitrary containing compact set. -/
theorem sectionRadius_concave (hd : 0 < finrank ℝ V)
    (hc : IsCompact K) (hc' : IsCompact L) (hf : Convex ℝ K) (hf' : Convex ℝ L)
    (h : 0 < volume.real K) (h' : 0 < volume.real L) (ht : IsCompact T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hsub : ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ T) :
    0 < volume.real T ∧ a * sectionRadius K + b * sectionRadius L ≤ sectionRadius T := by
  obtain ⟨x, hx⟩ := interior_nonempty_of_volume hf h
  obtain ⟨y, hy⟩ := interior_nonempty_of_volume hf' h'
  have h₁ := brunn_centered hd (hc.vadd (-x)) (hc'.vadd (-y)) (hf.vadd _) (hf'.vadd _)
    (by rw [interior_vadd]; exact ⟨x, hx, neg_add_cancel _⟩)
    (by rw [interior_vadd]; exact ⟨y, hy, neg_add_cancel _⟩)
    (sectionRadius_pos K) (sectionRadius_pos L)
    (by rw [sectionRadius_volume hd h, measureReal_def, measureReal_def, measure_vadd])
    (by rw [sectionRadius_volume hd h', measureReal_def, measureReal_def, measure_vadd]) ha hb
  have h₂ : a • ((-x) +ᵥ K) + b • ((-y) +ᵥ L) ⊆ (a • (-x) + b • (-y)) +ᵥ T := by
    rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, hsub w hw z hz, by simp only [vadd_eq_add, smul_add]; abel⟩
  have h₃ := h₁.trans (measureReal_mono h₂ (ht.vadd _).measure_lt_top.ne)
  rw [measureReal_def, measure_vadd] at h₃
  have hp := sectionRadius_pos K
  have hp' := sectionRadius_pos L
  have hr : 0 < a * sectionRadius K + b * sectionRadius L := by
    rcases ha.eq_or_lt with he | he
    · have : 0 < b := by linarith only [he, hab]
      positivity
    · positivity
  have ht' : 0 < volume.real T := (mul_pos (ballKappa_pos hd) (pow_pos hr _)).trans_le h₃
  refine ⟨ht', ?_⟩
  by_contra! hlt
  have hn := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (sectionRadius_pos T).le hd.ne')
    (ballKappa_pos hd)
  rw [sectionRadius_volume hd ht'] at hn
  exact h₃.not_gt hn

end PachSelection
