module

public import Mathlib

/-! # Entropy of the small shifts

A maximal orthonormal family of directions of large width gives the rank cutoff
without diagonalizing the ellipsoid. Bessel's inequality charges the squared
widths to the same Hilbert–Schmidt budget as the squared semiaxes. -/

@[expose] public section
namespace PachSelection

open MeasureTheory Metric Module Finset Real Filter
open scoped Pointwise InnerProductSpace

variable {ι W V : Type*} [Fintype ι]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R E η : ℝ}

private theorem maximal_finset_of_card_bound {α : Type*} (P : Finset α → Prop)
    (h0 : P ∅) {C : ℝ} (h : ∀ s, P s → (s.card : ℝ) ≤ C) :
    ∃ s, P s ∧ ∀ u, P u → u.card ≤ s.card := by
  classical
  let p := fun n : ℕ => ∃ s, P s ∧ s.card = n
  have hb (s) (hs : P s) : s.card ≤ ⌈C⌉₊ := by exact_mod_cast (h s hs).trans (Nat.le_ceil _)
  obtain ⟨s, hs, he⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le ⌈C⌉₊) ⟨∅, h0, rfl⟩
  refine ⟨s, hs, fun u hu => ?_⟩
  rw [he]
  exact le_of_not_gt fun hlt => Nat.findGreatest_is_greatest hlt (hb u hu) ⟨u, hu, rfl⟩

private theorem ball_net [MeasurableSpace V] [BorelSpace V] (hE : 0 < E) (hη : 0 < η) :
    ∃ s : Finset V, (s.card : ℝ) ≤ (1 + 2 * (E / η)) ^ finrank ℝ V ∧
      ∀ x : V, ‖x‖ ≤ E → ∃ y ∈ s, dist x y ≤ η := by
  classical
  let P := fun s : Finset V => (∀ x ∈ s, ‖x‖ ≤ E) ∧
    (s : Set V).Pairwise (fun x y => η < dist x y)
  have hbound (s) (hs : P s) : (s.card : ℝ) ≤ (1 + 2 * (E / η)) ^ finrank ℝ V := by
    let f := fun x : V => closedBall x (η / 2)
    have hd : (s : Set V).PairwiseDisjoint f := fun _ hx _ hy hne =>
      closedBall_disjoint_closedBall (by simpa only [add_halves] using hs.2 hx hy hne)
    have hsub : (⋃ x ∈ s, f x) ⊆ closedBall 0 (η / 2 + E) := by
      refine Set.iUnion₂_subset fun x hx => closedBall_subset_closedBall' ?_
      simp only [dist_zero_right, add_le_add_iff_left, hs.1 x hx]
    have hμ := measureReal_mono (μ := volume) hsub (isCompact_closedBall _ _).measure_lt_top.ne
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
        (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne),
      Measure.addHaar_real_closedBall _ _ (by positivity)] at hμ
    simp only [f, Measure.addHaar_real_closedBall _ _ (half_pos hη).le, sum_const,
      nsmul_eq_mul, ← mul_assoc] at hμ
    have hp : 0 < volume.real (ball (0 : V) 1) := by
      exact ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' (by finiteness)
    have hh := le_of_mul_le_mul_right hμ hp
    rw [show 1 + 2 * (E / η) = (η / 2 + E) / (η / 2) by field_simp,
      div_pow, le_div_iff₀ (by positivity)]
    exact hh
  obtain ⟨s, hs, hmax⟩ := maximal_finset_of_card_bound P (by simp [P]) hbound
  refine ⟨s, hbound s hs, fun x hx => ?_⟩
  by_contra! hn
  have hxs : x ∉ s := fun h => (hn x h).not_ge (by simpa using hη.le)
  have hi : P (insert x s) := by
    refine ⟨by simpa only [forall_mem_insert] using And.intro hx hs.1, ?_⟩
    intro y hy z hz hne
    rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
    · exact (hne rfl).elim
    · exact hn _ hz'
    · rw [dist_comm]; exact hn _ hy'
    · exact hs.2 hy' hz' hne
  simpa [card_insert_of_notMem hxs] using hmax _ hi

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
private theorem image_norm_le (T : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hE : 0 < E) (henergy : R ^ 2 * ∑ j, ‖T (b j)‖ ^ 2 ≤ E ^ 2)
    {z : W} (hz : ‖z‖ ≤ R) : ‖T z‖ ≤ E := by
  have he : T z = ∑ j, inner ℝ (b j) z • T (b j) := by
    simpa only [map_sum, map_smul, b.repr_apply_apply] using (congrArg T (b.sum_repr z)).symm
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply (sq_le_sq₀ (by positivity) hE.le).mp
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [b.sum_sq_norm_inner_right]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (by positivity)).trans henergy

private theorem adjoint_energy_le (T : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (s : Finset V) (hs : Orthonormal ℝ (fun x : s => (x : V))) :
    ∑ x : s, ‖LinearMap.adjoint T x‖ ^ 2 ≤ ∑ j, ‖T (b j)‖ ^ 2 := by
  simp_rw [← b.sum_sq_norm_inner_right, LinearMap.adjoint_inner_right]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp_rw [real_inner_comm _ (T (b j))]
  exact hs.sum_inner_products_le _

/-- Keep only large-width directions. Their span has rank at most `(E/η)²`,
and orthogonal projection discards a vector of norm at most `η` everywhere
on the image of the coefficient ball. -/
theorem ellipsoid_rank_cutoff (T : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hη : 0 < η) (henergy : R ^ 2 * ∑ j, ‖T (b j)‖ ^ 2 ≤ E ^ 2) :
    ∃ U : Submodule ℝ V, (finrank ℝ U : ℝ) ≤ (E / η) ^ 2 ∧
      ∀ z : W, ‖z‖ ≤ R → ‖T z - U.starProjection (T z)‖ ≤ η := by
  classical
  let P := fun s : Finset V => Orthonormal ℝ (fun x : s => (x : V)) ∧
    ∀ x ∈ s, η ≤ R * ‖LinearMap.adjoint T x‖
  have hbound (s) (hs : P s) : (s.card : ℝ) ≤ (E / η) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      _ = ∑ _x : s, η ^ 2 := by simp
      _ ≤ ∑ x : s, (R * ‖LinearMap.adjoint T x‖) ^ 2 :=
        sum_le_sum fun x _ => pow_le_pow_left₀ hη.le (hs.2 x x.property) 2
      _ = R ^ 2 * ∑ x : s, ‖LinearMap.adjoint T x‖ ^ 2 := by simp only [mul_pow, mul_sum]
      _ ≤ E ^ 2 := (mul_le_mul_of_nonneg_left (adjoint_energy_le T b s hs.1)
        (sq_nonneg R)).trans henergy
  have h0 : P ∅ := by simp [P, orthonormal_iff_ite]
  obtain ⟨s, hs, hmax⟩ := maximal_finset_of_card_bound P h0 hbound
  let U := Submodule.span ℝ (s : Set V)
  have hu : finrank ℝ U ≤ s.card := finrank_span_finset_le_card s
  refine ⟨U, le_trans (by exact_mod_cast hu) (hbound s hs), fun z hz => ?_⟩
  let v := T z - U.starProjection (T z)
  by_contra! hn
  have hv : 0 < ‖v‖ := hη.trans hn
  let u := ‖v‖⁻¹ • v
  have hunit : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hv.ne']
  have ho : v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hu' : u ∈ Uᗮ := Uᗮ.smul_mem _ ho
  have hu0 (y) (hy : y ∈ s) : inner ℝ u y = 0 :=
    (U.mem_orthogonal' _).mp hu' _ (Submodule.subset_span hy)
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have hus : u ∉ s := fun h => one_ne_zero (huu.symm.trans (hu0 _ h))
  have hi : inner ℝ (T z) u = ‖v‖ := by
    have hp : inner ℝ (U.starProjection (T z)) u = 0 :=
      (U.mem_orthogonal _).mp hu' _ (U.starProjection_apply_mem _)
    calc
      _ = inner ℝ v u := by simp [v, inner_sub_left, hp]
      _ = ‖v‖ := by
        unfold u
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
  have hw : η ≤ R * ‖LinearMap.adjoint T u‖ := by
    rw [← LinearMap.adjoint_inner_right] at hi
    exact (show η ≤ ‖v‖ from hn.le).trans (hi.symm.le.trans
      ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))))
  have hin : P (insert u s) := by
    refine ⟨orthonormal_subtype_iff_ite.mpr ?_, by
      simpa only [forall_mem_insert] using And.intro hw hs.2⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · simpa using huu
    · rw [hu0 _ hy', ite_eq_right (ne_of_mem_of_not_mem hy' hus).symm]
    · rw [real_inner_comm, hu0 _ hx', ite_eq_right (ne_of_mem_of_not_mem hx' hus)]
    · exact (orthonormal_subtype_iff_ite.mp hs.1) x hx' y hy'
  simpa [card_insert_of_notMem hus] using hmax _ hin

variable [MeasurableSpace V] [BorelSpace V]

/-- A net of mesh `2η` for a possibly singular ellipsoid. Only the cutoff
subspace incurs the cost of a ball covering. -/
theorem ellipsoid_net (T : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hE : 0 < E) (hη : 0 < η) (henergy : R ^ 2 * ∑ j, ‖T (b j)‖ ^ 2 ≤ E ^ 2) :
    ∃ s : Finset V, (s.card : ℝ) ≤ exp ((E / η) ^ 2 * log (1 + 2 * (E / η))) ∧
      ∀ z : W, ‖z‖ ≤ R → ∃ y ∈ s, ‖T z - y‖ ≤ 2 * η := by
  classical
  obtain ⟨U, hr, hp⟩ := ellipsoid_rank_cutoff T b hη henergy
  obtain ⟨s, hc, hs⟩ := ball_net (V := U) hE hη
  refine ⟨s.image Subtype.val, ?_, fun z hz => ?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (hc.trans ?_)
    have hn : 1 ≤ 1 + 2 * (E / η) := le_add_of_nonneg_right (by positivity)
    have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (log_nonneg hn))
    rwa [exp_nat_mul, exp_log (by positivity)] at h
  · let x : U := ⟨U.starProjection (T z), U.starProjection_apply_mem _⟩
    obtain ⟨y, hy, hxy⟩ := hs x ((U.norm_starProjection_apply_le _).trans
      (image_norm_le T b hE henergy hz))
    refine ⟨y, mem_image_of_mem _ hy, ?_⟩
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle _ (x : V) _).trans
      (add_le_add (by rw [dist_eq_norm]; exact hp z hz) hxy)

/-- The uniform charge for the ellipsoid and the extra scalar coordinate
of the separating-mean cut of radius `t/2`. -/
noncomputable def shiftEntropy (d : ℕ) (δ h L t : ℝ) : ℝ :=
  let q := 8 * L / (h * δ ^ 2)
  (1 + 2 * (L / √d) / t) * exp (q ^ 2 * log (1 + 2 * q))

variable {δ h L r t : ℝ} {A K : Set V} {Q : Set W}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Uniform squared semiaxis budget after multiplying the physical
ellipsoid by `r/h`. No nondegeneracy of the rows is needed. -/
theorem shift_ellipsoid_energy (B : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hd : 0 < finrank ℝ V) (hk : Fintype.card ι ≤ finrank ℝ V)
    (hB : ∀ j, ‖B (b j)‖ ≤ δ⁻¹)
    (hr : 0 < r) (hr' : r ≤ 2) (hδ : 0 < δ) (hh : 0 < h) (L : ℝ) :
    (L / √(finrank ℝ V)) ^ 2 * ∑ j, ‖(r • (h⁻¹ • B)) (b j)‖ ^ 2 ≤
      (2 * L / (h * δ)) ^ 2 := by
  have hd' : 0 < (finrank ℝ V : ℝ) := by exact_mod_cast hd
  have hs : ∑ j, ‖(r • (h⁻¹ • B)) (b j)‖ ^ 2 ≤
      (finrank ℝ V : ℝ) * (2 * (h⁻¹ * δ⁻¹)) ^ 2 := by
    calc
      _ ≤ ∑ _j : ι, (2 * (h⁻¹ * δ⁻¹)) ^ 2 := by
        refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [LinearMap.smul_apply, LinearMap.smul_apply, norm_smul, norm_smul,
          Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
        exact mul_le_mul hr' (mul_le_mul_of_nonneg_left (hB j) (by positivity))
          (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  rw [div_pow, sq_sqrt hd'.le]
  field_simp

private theorem translate_cover_volume {D S : Set V} (hD : IsCompact D)
    (s : Finset V) (hc : ∀ x ∈ S, ∃ y ∈ s, x - y ∈ D) :
    volume.real S ≤ (s.card : ℝ) * volume.real D := by
  let f := fun y : V => (fun x => x + -y) ⁻¹' D
  have hm (y : V) : volume.real (f y) = volume.real D := by
    simp only [Measure.real_def, f, measure_preimage_add_right]
  have hsub : S ⊆ ⋃ y ∈ s, f y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hc x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, by simpa only [f, Set.mem_preimage, sub_eq_add_neg] using hxy⟩
  have hcomp : IsCompact (⋃ y ∈ s, f y) :=
    s.finite_toSet.isCompact_biUnion fun y _ =>
      (Homeomorph.addRight (-y)).isClosedEmbedding.isCompact_preimage hD
  exact (measureReal_mono hsub hcomp.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le s f).trans_eq (by simp only [hm, sum_const, nsmul_eq_mul]))

/-- The volume numerator is uniform even with arbitrarily small thickening.
The rescaling is paid for exactly by the definition of the volume radius. -/
theorem shift_volume_entropy (B : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hd : 0 < finrank ℝ V) (hk : Fintype.card ι ≤ finrank ℝ V)
    (hB : ∀ j, ‖B (b j)‖ ≤ δ⁻¹) (hQ : Q ⊆ closedBall 0 (L / √(finrank ℝ V)))
    (hK : IsCompact K) (hA : r • A ⊆ K + closedBall 0 (δ / 2))
    (hvol : volume.real (K + closedBall 0 δ) =
      r ^ finrank ℝ V * volume.real (closedBall (0 : V) 1))
    (hr : 0 < r) (hr' : r ≤ 2) (hδ : 0 < δ) (hh : 0 < h) (hL : 0 < L) :
    volume.real (A + (h⁻¹ • B) '' Q) ≤
      exp ((8 * L / (h * δ ^ 2)) ^ 2 * log (1 + 2 * (8 * L / (h * δ ^ 2)))) *
      volume.real (closedBall (0 : V) 1) := by
  have he := shift_ellipsoid_energy B b hd hk hB hr hr' hδ hh L
  obtain ⟨s, hs, hn⟩ := ellipsoid_net _ b (by positivity) (show 0 < δ / 4 by positivity) he
  rw [show 2 * L / (h * δ) / (δ / 4) = 8 * L / (h * δ ^ 2) by field_simp; ring] at hs
  have hc : ∀ x ∈ r • (A + (h⁻¹ • B) '' Q), ∃ y ∈ s, x - y ∈ K + closedBall 0 δ := by
    rintro _ ⟨_, ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨k, hk', w, hw, hkw⟩ := hA ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hzy⟩ := hn z (by simpa only [mem_closedBall, dist_zero_right] using hQ hz)
    refine ⟨y, hy, k, hk', w + ((r • (h⁻¹ • B)) z - y), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right] at hw ⊢
      exact (norm_add_le _ _).trans ((add_le_add hw hzy).trans_eq (by ring))
    · dsimp only at hkw ⊢
      rw [← add_assoc, hkw, smul_add, LinearMap.smul_apply, add_sub_assoc]
  have hμ := translate_cover_volume (hK.add (isCompact_closedBall _ _)) s hc
  have hscale (D : Set V) : volume.real (r • D) = r ^ finrank ℝ V * volume.real D := by
    rw [Measure.real_def, Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Measure.real_def]
  rw [hscale, hvol, mul_left_comm (s.card : ℝ)] at hμ
  exact (le_of_mul_le_mul_left hμ (by positivity)).trans
    (mul_le_mul_of_nonneg_right hs measureReal_nonneg)

/-- The density numerator in the centered shift bound, including the
separating-mean charge, relative to the ambient unit ball. -/
theorem shift_density_entropy (B : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hd : 0 < finrank ℝ V) (hk : Fintype.card ι ≤ finrank ℝ V)
    (hB : ∀ j, ‖B (b j)‖ ≤ δ⁻¹) (hQ : Q ⊆ closedBall 0 (L / √(finrank ℝ V)))
    (hK : IsCompact K) (hA : r • A ⊆ K + closedBall 0 (δ / 2))
    (hvol : volume.real (K + closedBall 0 δ) =
      r ^ finrank ℝ V * volume.real (closedBall (0 : V) 1))
    (hr : 0 < r) (hr' : r ≤ 2) (hδ : 0 < δ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t) :
    (1 + 2 * (L / √(finrank ℝ V)) / t) * volume.real (A + (h⁻¹ • B) '' Q) ≤
      shiftEntropy (finrank ℝ V) δ h L t * volume.real (closedBall (0 : V) 1) := by
  unfold shiftEntropy
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (shift_volume_entropy B b hd hk hB hQ hK hA hvol hr hr' hδ hh hL) (by positivity)

/-- The relative-to-uniform density bound for the cut of radius `t` itself.
The stronger numerator estimate above allows halving that radius. -/
theorem shift_density_relative (B : W →ₗ[ℝ] V) (b : OrthonormalBasis ι ℝ W)
    (hd : 0 < finrank ℝ V) (hk : Fintype.card ι ≤ finrank ℝ V)
    (hB : ∀ j, ‖B (b j)‖ ≤ δ⁻¹) (hQ : Q ⊆ closedBall 0 (L / √(finrank ℝ V)))
    (hK : IsCompact K) (hA : r • A ⊆ K + closedBall 0 (δ / 2))
    (hvol : volume.real (K + closedBall 0 δ) =
      r ^ finrank ℝ V * volume.real (closedBall (0 : V) 1))
    (hr : 0 < r) (hr' : r ≤ 2) (hδ : 0 < δ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t)
    (hpos : 0 < volume.real A) :
    (1 + L / (t * √(finrank ℝ V))) * (volume.real (A + (h⁻¹ • B) '' Q) / volume.real A) ≤
      shiftEntropy (finrank ℝ V) δ h L t *
        (volume.real (closedBall (0 : V) 1) / volume.real A) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    (shift_density_entropy B b hd hk hB hQ hK hA hvol hr hr' hδ hh hL ht)
  rw [mul_comm t, div_mul_eq_div_div, two_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) ht.le)

theorem shiftEntropy_one_le (d : ℕ) (hδ : 0 < δ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t) :
    1 ≤ shiftEntropy d δ h L t := by
  unfold shiftEntropy
  dsimp only
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (one_le_exp_iff.mpr (mul_nonneg (sq_nonneg _)
      (log_nonneg (le_add_of_nonneg_right (by positivity)))))

theorem shiftEntropy_pos (d : ℕ) (δ h : ℝ) (hL : 0 < L) (ht : 0 < t) :
    0 < shiftEntropy d δ h L t := by
  unfold shiftEntropy
  dsimp only
  positivity

/-- Scalar bound for the separating-mean coordinate in the paper's schedule. -/
private theorem cut_log_le {d : ℝ} (hd : 1 ≤ d) :
    log (1 + 2 * (4 * log d / √d) / d ^ (-3 : ℤ)) ≤ 11 * log d := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hl : 0 ≤ log d := log_nonneg hd
  have hs : 1 ≤ √d := by simpa using sqrt_le_sqrt hd
  have hp : 1 ≤ d ^ 3 := one_le_pow₀ hd
  calc
    _ ≤ log ((1 + 8 * log d) * d ^ 3) := by
      apply log_le_log (by positivity)
      rw [zpow_neg, zpow_ofNat, div_inv_eq_mul, add_mul, one_mul]
      refine add_le_add hp (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h := div_le_self (show 0 ≤ 4 * log d by positivity) hs
      linarith
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity), log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (show 0 < 1 + 8 * log d by positivity)]

/-- Explicit cubic-log estimate. The exponent of `d` here is exactly
`4a + 4a · 10⁻⁹`, not an unspecified `o(1)` loss. -/
theorem shiftEntropy_log_le {d : ℕ} (hd : 1 ≤ (d : ℝ)) (hx : 1 ≤ log d) :
    log (shiftEntropy d ((d : ℝ) ^ (-(1 / 8 : ℝ)))
      (exp (-2 * (log d / 8 / 1000000000))) (4 * log d) ((d : ℝ) ^ (-3 : ℤ))) ≤
    77824 * log d ^ 3 * (d : ℝ) ^ (0.5000000005 : ℝ) := by
  let x := log d
  let a : ℝ := 0.25000000025
  let q := 32 * x * exp (x * a)
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ha : 0 < a := by norm_num [a]
  have he : 1 ≤ exp (x * a) := one_le_exp_iff.mpr (by positivity)
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le (by change 1 ≤ 32 * log d; linarith) he
  have heq : 8 * (4 * log d) /
      (exp (-2 * (log d / 8 / 1000000000)) * ((d : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2) = q := by
    rw [rpow_def_of_pos hd0, ← exp_nat_mul, ← exp_add, div_eq_mul_inv, ← exp_neg]
    unfold q x a
    push_cast
    ring_nf
  have hlog : log (1 + 2 * q) ≤ 65 * x := by
    calc
      _ ≤ log ((1 + 64 * x) * exp (x * a)) := by
        apply log_le_log (by linarith)
        unfold q
        linarith only [he]
      _ ≤ _ := by
        rw [log_mul (by positivity) (by positivity), log_exp]
        unfold a
        linarith [log_le_sub_one_of_pos (show 0 < 1 + 64 * x by positivity)]
  unfold shiftEntropy
  dsimp only
  have hl : 0 < log d := hx0
  rw [heq, log_mul (by positivity) (by positivity), log_exp]
  calc
    _ ≤ 11 * x + q ^ 2 * (65 * x) :=
      add_le_add (cut_log_le hd) (mul_le_mul_of_nonneg_left hlog (sq_nonneg q))
    _ ≤ 76 * x * q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hq) hx0.le]
    _ = _ := by
      unfold q x a
      rw [mul_pow (32 * log d), ← exp_nat_mul, rpow_def_of_pos hd0]
      push_cast
      ring_nf

/-- A power bound with slack for the quantitative residual in the final
retention estimate. -/
theorem shiftEntropy_log_eventually_le :
    ∀ᶠ d : ℕ in atTop, log (shiftEntropy d ((d : ℝ) ^ (-(1 / 8 : ℝ)))
      (exp (-2 * (log d / 8 / 1000000000))) (4 * log d) ((d : ℝ) ^ (-3 : ℤ))) ≤
      (d : ℝ) ^ (0.51 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (show 0 < (0.51 : ℝ) - 0.5000000005 by norm_num)).bound
    (show (0 : ℝ) < 1 / 77824 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with d hb hd hx
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  have hx0 : 0 < log d := zero_lt_one.trans_le hx
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, Real.norm_of_nonneg
    (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  refine (shiftEntropy_log_le hd hx).trans ?_
  calc
    _ ≤ (d : ℝ) ^ ((0.51 : ℝ) - 0.5000000005) * (d : ℝ) ^ (0.5000000005 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
    _ = _ := by rw [← rpow_add hd0, sub_add_cancel]

/-- In particular the entire density numerator costs `exp(o(d))`. -/
theorem shiftEntropy_isLittleO :
    (fun d : ℕ => log (shiftEntropy d ((d : ℝ) ^ (-(1 / 8 : ℝ)))
      (exp (-2 * (log d / 8 / 1000000000))) (4 * log d) ((d : ℝ) ^ (-3 : ℤ)))) =o[atTop]
      (fun d : ℕ => (d : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.49 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [shiftEntropy_log_eventually_le, ht.eventually (gt_mem_nhds hc),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)]
    with d hb he hd
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans hd
  have hl : 0 < log d := log_pos hd
  rw [Real.norm_of_nonneg (log_nonneg (shiftEntropy_one_le d
    (by positivity) (by positivity) (by positivity) (by positivity))), Real.norm_of_nonneg hd0.le]
  refine hb.trans ?_
  calc
    _ = (d : ℝ) ^ (-(0.49 : ℝ)) * d := by
      rw [show (0.51 : ℝ) = -0.49 + 1 by norm_num, rpow_add hd0, rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt he) hd0.le

end PachSelection
