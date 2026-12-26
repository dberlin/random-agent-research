module

public import PachProject
public import PachRate
public import PachHistory

/-! Coordinate replacement and the exact projected Gram Jacobian for §7.3. -/

@[expose] public section

namespace PachSelection

open Module Submodule
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Change only the coordinates along `L`, allowing dependence on the entire input. -/
noncomputable def replaceAlong (L : Submodule ℝ V) (A : V →ₗ[ℝ] L) : V →ₗ[ℝ] V :=
  LinearMap.id + L.subtype.comp (A - L.orthogonalProjectionOnto.toLinearMap)

variable (L : Submodule ℝ V) (A : V →ₗ[ℝ] L)

theorem replaceAlong_apply (x : V) :
    replaceAlong L A x = x + ((A x - L.orthogonalProjectionOnto x : L) : V) := rfl

theorem replaceAlong_proj (x : V) :
    L.orthogonalProjectionOnto (replaceAlong L A x) = A x := by
  rw [replaceAlong_apply, map_add, orthogonalProjectionOnto_mem_subspace_eq_self,
    add_sub_cancel]

theorem replaceAlong_perp (x : V) :
    Lᗮ.orthogonalProjectionOnto (replaceAlong L A x) = Lᗮ.orthogonalProjectionOnto x := by
  rw [replaceAlong_apply, map_add, orthogonalProjectionOnto_orthogonal_apply_eq_zero
    (A x - L.orthogonalProjectionOnto x : L).property, add_zero]

theorem det_replaceAlong :
    LinearMap.det (replaceAlong L A) = LinearMap.det (A.comp L.subtype) := by
  have hsub (x : V) : replaceAlong L A x - x ∈ L := by
    rw [replaceAlong_apply, add_sub_cancel_left]
    exact Subtype.property _
  have h : L ≤ L.comap (replaceAlong L A) := by
    intro x hx
    exact show replaceAlong L A x ∈ L from by
      simpa only [sub_add_cancel] using L.add_mem (hsub x) hx
  have hr : (replaceAlong L A).restrict h = A.comp L.subtype := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change replaceAlong L A x = (A x : V)
    rw [replaceAlong_apply, orthogonalProjectionOnto_mem_subspace_eq_self]
    exact congrArg L.subtype (add_sub_cancel x (A x))
  have hq : L.mapQ L (replaceAlong L A) h = 1 := by
    apply L.quot_hom_ext
    intro x
    exact (Submodule.Quotient.eq L).mpr (hsub x)
  rw [LinearMap.det_eq_det_mul_det L _ h, hr, hq, map_one, mul_one]

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [FiniteDimensional ℝ V] in
theorem det_sq_eq_gram_basis (B : OrthonormalBasis J ℝ V) (D : V →ₗ[ℝ] V) :
    LinearMap.det D ^ 2 = (Matrix.gram ℝ (fun j => D (B j))).det := by
  have hM : (Matrix.of fun i j => B.repr (D (B j)) i) =
      LinearMap.toMatrix B.toBasis B.toBasis D := by
    ext i j
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, B.coe_toBasis_repr_apply, B.coe_toBasis]
  rw [Matrix.gram_eq_conjTranspose_mul B, hM, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, sq]

omit [FiniteDimensional ℝ V] in
private theorem gram_isometry_entry {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (e : V ≃ₗᵢ[ℝ] Z) (x y : V) : inner ℝ (e x) (e y) = inner ℝ x y :=
  e.inner_map_map x y

variable (W : Submodule ℝ V) (P : V →ₗ[ℝ] V) (b : J → W)

/-- Compress the observation into the good span without changing the Gram matrix
on the selected directions. No projection or contraction hypothesis on `P` is needed. -/
theorem exists_gram_compression (hb : Orthonormal ℝ b)
    (hp : (Matrix.gram ℝ (fun j => P (b j))).det ≠ 0) :
    ∃ C : V →ₗ[ℝ] (span ℝ (Set.range b)), (∀ x, ‖C x‖ ≤ ‖P x‖) ∧
      LinearMap.det ((C.comp W.subtype).comp (span ℝ (Set.range b)).subtype) ^ 2 =
        (Matrix.gram ℝ (fun j => P (b j))).det := by
  let U := span ℝ (Set.range b)
  let p : J → V := fun j => P (b j)
  let Y := span ℝ (Set.range p)
  have hY : finrank ℝ Y = Fintype.card J :=
    finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero hp)
  have ho : Orthonormal ℝ (Basis.span hb.linearIndependent) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change inner ℝ (((Basis.span hb.linearIndependent) i) : W)
      (((Basis.span hb.linearIndependent) j) : W) = _
    rw [Basis.coe_span_apply, Basis.coe_span_apply]
    exact orthonormal_iff_ite.mp hb i j
  let B : OrthonormalBasis J ℝ U := (Basis.span hb.linearIndependent).toOrthonormalBasis ho
  have hB (j : J) : (B j : W) = b j := by
    unfold B
    rw [Basis.coe_toOrthonormalBasis, Basis.coe_span_apply]
  let F := (stdOrthonormalBasis ℝ Y).reindex (Fintype.equivFinOfCardEq hY.symm).symm
  let e : Y ≃ₗᵢ[ℝ] U := F.repr.trans B.repr.symm
  let C : V →ₗ[ℝ] U := e.toLinearEquiv.toLinearMap.comp
    (Y.orthogonalProjectionOnto.toLinearMap.comp P)
  let D := (C.comp W.subtype).comp U.subtype
  refine ⟨C, fun x => ?_, ?_⟩
  · change ‖e (Y.orthogonalProjectionOnto (P x))‖ ≤ _
    rw [e.norm_map]
    exact Y.norm_orthogonalProjectionOnto_apply_le _
  · let y : J → Y := fun j => ⟨p j, subset_span (Set.mem_range_self j)⟩
    have hD (j : J) : D (B j) = e (y j) := by
      change e (Y.orthogonalProjectionOnto (P (W.subtype (B j : W)))) = _
      rw [hB]
      exact congrArg e (orthogonalProjectionOnto_mem_subspace_eq_self (y j))
    change LinearMap.det D ^ 2 = (Matrix.gram ℝ p).det
    rw [det_sq_eq_gram_basis B]
    congr 1
    ext i j
    rw [Matrix.gram_apply, hD, hD]
    exact gram_isometry_entry (V := Y) (Z := U) e (y i) (y j)

/-- The two replacements share one Jacobian, including on translated fibers. -/
theorem two_stage_replacement (U : Submodule ℝ W) (C : V →ₗ[ℝ] U) :
    ∃ (A : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V),
      LinearMap.det T = LinearMap.det (A.comp W.subtype) ∧
      LinearMap.det (A.comp W.subtype) = LinearMap.det ((C.comp W.subtype).comp U.subtype) ∧
      (∀ x, U.orthogonalProjectionOnto (A x) = C x) ∧
      (∀ x, Uᗮ.orthogonalProjectionOnto (A x) =
        Uᗮ.orthogonalProjectionOnto (W.orthogonalProjectionOnto x)) ∧
      (∀ x, W.orthogonalProjectionOnto (T x) = A x) ∧
      (∀ x, Wᗮ.orthogonalProjectionOnto (T x) = Wᗮ.orthogonalProjectionOnto x) := by
  let Q := W.orthogonalProjectionOnto.toLinearMap
  let A := Q + U.subtype.comp (C - U.orthogonalProjectionOnto.toLinearMap.comp Q)
  have ha (x : V) : A x = W.orthogonalProjectionOnto x +
      ((C x - U.orthogonalProjectionOnto (W.orthogonalProjectionOnto x) : U) : W) := rfl
  have hr : A.comp W.subtype = replaceAlong U (C.comp W.subtype) := by
    apply LinearMap.ext
    intro w
    change A w = _
    rw [ha, orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  refine ⟨A, replaceAlong W A, det_replaceAlong W A, hr ▸ ?_, ?_, ?_,
    replaceAlong_proj W A, replaceAlong_perp W A⟩
  · exact det_replaceAlong U _
  · intro x
    rw [ha, map_add, orthogonalProjectionOnto_mem_subspace_eq_self, add_sub_cancel]
  · intro x
    rw [ha, map_add, orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (C x - U.orthogonalProjectionOnto (W.orthogonalProjectionOnto x) : U).property, add_zero]

/-- Rectangle API: `A` controls both radii, `T` preserves the transverse coordinate,
and the ambient and fiber determinants both have square equal to the projected Gram. -/
theorem exists_fiber_jacobian (hb : Orthonormal ℝ b)
    (hp : (Matrix.gram ℝ (fun j => P (b j))).det ≠ 0) :
    ∃ (U : Submodule ℝ W) (A : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V),
      finrank ℝ U = Fintype.card J ∧
      LinearMap.det T = LinearMap.det (A.comp W.subtype) ∧
      LinearMap.det (A.comp W.subtype) ^ 2 = (Matrix.gram ℝ (fun j => P (b j))).det ∧
      (∀ x, ‖U.orthogonalProjectionOnto (A x)‖ ≤ ‖P x‖) ∧
      (∀ x, ‖Uᗮ.orthogonalProjectionOnto (A x)‖ ≤ ‖x‖) ∧
      (∀ x, W.orthogonalProjectionOnto (T x) = A x) ∧
      (∀ x, Wᗮ.orthogonalProjectionOnto (T x) = Wᗮ.orthogonalProjectionOnto x) := by
  obtain ⟨C, hC, hd⟩ := exists_gram_compression W P b hb hp
  obtain ⟨A, T, ht, ha, hu, hv, hw, hz⟩ := two_stage_replacement W _ C
  refine ⟨_, A, T, finrank_span_eq_card hb.linearIndependent, ht, ?_, ?_, ?_, hw, hz⟩
  · rw [ha, hd]
  · intro x
    rw [hu]
    exact hC x
  · intro x
    rw [hv]
    exact (norm_orthogonalProjectionOnto_apply_le _ _).trans
      (W.norm_orthogonalProjectionOnto_apply_le x)

end PachSelection

namespace PachSelection

open MeasureTheory Module Submodule Metric
open scoped InnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Orthogonal splitting into an ordinary product, so that rectangles have product volume. -/
theorem volume_orthogonal_rectangle_le (L : Submodule ℝ V) (F : Set L) (G : Set Lᗮ) :
    volume {x : V | L.orthogonalProjectionOnto x ∈ F ∧ Lᗮ.orthogonalProjectionOnto x ∈ G}
      ≤ volume F * volume G := by
  have h := (WithLp.volume_preserving_ofLp L Lᗮ).measure_preimage_le (F ×ˢ G)
  rw [Measure.volume_eq_prod L Lᗮ, Measure.prod_prod] at h
  refine (measure_mono ?_).trans
    ((L.orthogonalDecomposition.measurePreserving.measure_preimage_le _).trans h)
  intro x hx
  rw [Set.mem_preimage, L.orthogonalDecomposition_apply]
  exact hx

/-- Euclidean ball volume, including dimension zero. -/
theorem volume_real_closedBall_eq_kappa (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Z) r) = ballKappa (finrank ℝ Z) * r ^ finrank ℝ Z := by
  rw [Measure.addHaar_real_closedBall' volume _ hr, mul_comm]
  let e := (stdOrthonormalBasis ℝ Z).repr
  have h := e.measurePreserving.measure_preimage
    (measurableSet_closedBall (x := 0) (ε := (1 : ℝ))).nullMeasurableSet
  rw [e.preimage_closedBall, map_zero] at h
  exact congrArg (fun v : ℝ≥0∞ => v.toReal * r ^ finrank ℝ Z) h

variable (W : Submodule ℝ V) (P : V →ₗ[ℝ] V) (D : Set V) {R ρ : ℝ}

/-- Both rectangle inclusions use the same good-coordinate replacement. The translations
of the sections are unrestricted, and none of the sets need to be measurable. -/
theorem fiber_rectangle_bounds (U : Submodule ℝ W) (A : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (hT : LinearMap.det T = LinearMap.det (A.comp W.subtype))
    (hu : ∀ x, ‖U.orthogonalProjectionOnto (A x)‖ ≤ ‖P x‖)
    (hv : ∀ x, ‖Uᗮ.orthogonalProjectionOnto (A x)‖ ≤ ‖x‖)
    (hw : ∀ x, W.orthogonalProjectionOnto (T x) = A x)
    (hz : ∀ x, Wᗮ.orthogonalProjectionOnto (T x) = Wᗮ.orthogonalProjectionOnto x)
    (hD : ∀ x ∈ D, ‖x‖ ≤ R ∧ ‖P x‖ ≤ ρ) :
    let δ := ENNReal.ofReal |LinearMap.det (A.comp W.subtype)|
    let B := volume (closedBall (0 : Uᗮ) R) * volume (closedBall (0 : U) ρ)
    δ * volume D ≤ B * volume (Wᗮ.orthogonalProjectionOnto '' D) ∧
      ∀ c : V, δ * volume {w : W | c + (w : V) ∈ D} ≤ B := by
  let Z := {w : W | U.orthogonalProjectionOnto w ∈ closedBall 0 ρ ∧
    Uᗮ.orthogonalProjectionOnto w ∈ closedBall 0 R}
  have hZ : volume Z ≤ volume (closedBall (0 : Uᗮ) R) * volume (closedBall (0 : U) ρ) := by
    rw [mul_comm]
    exact volume_orthogonal_rectangle_le U _ _
  have hA (x : V) (hx : x ∈ D) : A x ∈ Z := by
    simp only [Z, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact ⟨(hu x).trans (hD x hx).2, (hv x).trans (hD x hx).1⟩
  constructor
  · rw [← hT, ← Measure.addHaar_image_linearMap]
    refine (measure_mono ?_).trans ((volume_orthogonal_rectangle_le W Z
      (Wᗮ.orthogonalProjectionOnto '' D)).trans (mul_le_mul_of_nonneg_right hZ (by positivity)))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [hw]; exact hA x hx, x, hx, (hz x).symm⟩
  · intro c
    rw [← Measure.addHaar_image_linearMap]
    refine (measure_mono ?_).trans ((measure_preimage_add volume (A c) Z).le.trans hZ)
    rintro _ ⟨w, hw', rfl⟩
    change A c + A (w : V) ∈ Z
    rw [← map_add]
    exact hA _ hw'

variable {J : Type*} [Fintype J] [DecidableEq J] (b : J → W)

/-- Projected Gram control gives the volume bound relative to the orthogonal projection,
and the same factor bounds every translated section of the body. -/
theorem gram_volume_bounds (hb : Orthonormal ℝ b) {t : ℝ} (ht : 0 < t)
    (hg : (t ^ Fintype.card J) ^ 2 ≤ (Matrix.gram ℝ (fun j => P (b j))).det)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hD : ∀ x ∈ D, ‖x‖ ≤ R ∧ ‖P x‖ ≤ ρ) :
    let a := Fintype.card J
    let n := finrank ℝ W - a
    let H := ballKappa n * R ^ n * ballKappa a * (ρ / t) ^ a
    volume.real D ≤ H * volume.real (Wᗮ.orthogonalProjectionOnto '' D) ∧
      ∀ c : V, volume.real {w : W | c + (w : V) ∈ D} ≤ H := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (t ^ Fintype.card J) ^ 2) hg
  obtain ⟨U, A, T, hU, hT, hdet, hu, hv, hw, hz⟩ := exists_fiber_jacobian W P b hb hp.ne'
  obtain ⟨hvol, hfib⟩ := fiber_rectangle_bounds W P D U A T hT hu hv hw hz hD
  have hperp : finrank ℝ Uᗮ = finrank ℝ W - Fintype.card J := by
    have := U.finrank_add_finrank_orthogonal
    omega
  have hδ : t ^ Fintype.card J ≤ |LinearMap.det (A.comp W.subtype)| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, hdet]
    exact hg
  have hproj : volume (Wᗮ.orthogonalProjectionOnto '' D) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono ?_)
      (measure_closedBall_lt_top (x := (0 : Wᗮ)) (r := R))
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact (Wᗮ.norm_orthogonalProjectionOnto_apply_le x).trans (hD x hx).1
  have bound (s m : ℝ≥0∞) (hm : m ≠ ∞)
      (hs : ENNReal.ofReal |LinearMap.det (A.comp W.subtype)| * s ≤
        volume (closedBall (0 : Uᗮ) R) * volume (closedBall (0 : U) ρ) * m) :
      s.toReal ≤ ballKappa (finrank ℝ W - Fintype.card J) * R ^ (finrank ℝ W - Fintype.card J) *
        ballKappa (Fintype.card J) * (ρ / t) ^ Fintype.card J * m.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne) hm) hs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      volume_real_closedBall_eq_kappa _ hR, volume_real_closedBall_eq_kappa _ hρ,
      hU, hperp] at h
    have hl := (mul_le_mul_of_nonneg_right hδ ENNReal.toReal_nonneg).trans h
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hl
  refine ⟨bound _ _ hproj hvol, fun c => ?_⟩
  simpa only [measureReal_def, ENNReal.toReal_one, mul_one] using
    bound (volume {w : W | c + (w : V) ∈ D}) 1 ENNReal.one_ne_top
      (by rw [mul_one]; exact hfib c)

end PachSelection

namespace PachSelection

open Matrix Finset Module MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {ι : Fin d → Type*}
    {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
    {E : Fin d → Matrix (Fin d) (Fin d) ℝ} {t : ℝ} {S : Finset (Fin d)}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {a : Fin d → ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin d)} {τ : Fin d → ℕ} {G : Fin d → Finset (Fin d)}

private theorem direction_mem {I : Finset (Fin d)} {j : Fin d} (hj : j ∈ I)
    (he : prev τ S j ⊆ I) : NormedSpace.normalize (res x τ S j) ∈ sp x I := by
  have hsub : sp x (prev τ S j) ≤ sp x I := by
    apply Submodule.span_mono
    rintro _ ⟨l,rfl⟩
    exact ⟨⟨l.val, he l.property⟩, rfl⟩
  have hx : x j ∈ sp x I := Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  rw [NormedSpace.normalize, res, Submodule.starProjection_orthogonal_val]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (hsub (Submodule.starProjection_apply_mem _ _)))

/-- The same directions work for every good subfamily. They are orthogonal
    against the whole earlier raw span, not just the earlier good rows. -/
theorem RowHistory.directions (h : RowHistory w v E t S W a x τ G)
    {I : Finset (Fin d)} (hi : I ⊆ S) :
    ∃ b : I → W, Orthonormal ℝ b ∧ ∀ j : I, (b j : EuclideanSpace ℝ (Fin d)) =
      NormedSpace.normalize (res x τ S j.val) := by
  let u := fun j => NormedSpace.normalize (res x τ S j)
  have mem (j : I) : u j.val ∈ W := by
    rw [← h.span_eq]
    exact direction_mem (hi j.property) (filter_subset _ _)
  let b : I → W := fun j => ⟨u j.val, mem j⟩
  have orth (i j : I) (lt : τ i < τ j) : inner ℝ (b j) (b i) = 0 := by
    let L := sp x (prev τ S j)
    have hj : u j ∈ Lᗮ := Submodule.smul_mem _ _ (Lᗮ.starProjection_apply_mem (x j))
    have hi' : u i ∈ L := by
      apply direction_mem (mem_filter.mpr ⟨hi i.property,lt⟩)
      intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans lt⟩
    exact (Submodule.mem_orthogonal' L (u j)).mp hj _ hi'
  refine ⟨b, ⟨fun i => (h.step _ (hi i.property)).2.1, ?_⟩, fun _ => rfl⟩
  intro i j ne
  rcases lt_trichotomy (τ i) (τ j) with lt | eq | gt
  · rw [real_inner_comm]; exact orth i j lt
  · exact False.elim (ne (Subtype.ext (h.inj (hi i.property) (hi j.property) eq)))
  · exact orth j i gt

/-- For the actual selected span, bound the body relative to its transverse
    projection and every translated fiber, also when no row is good. -/
theorem ForcedRows.volume_bounds (f : ForcedRows w v E t S W a) (ht : 0 < t)
    (k : Fin d) (D : Set (EuclideanSpace ℝ (Fin d))) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ R ∧ ‖(E k).toEuclideanLin y‖ ≤ ρ) :
    let n := S.card - a k
    let H := ballKappa n * R ^ n * ballKappa (a k) * (ρ / t) ^ a k
    volume.real D ≤ H * volume.real (Wᗮ.orthogonalProjectionOnto '' D) ∧
      ∀ c : EuclideanSpace ℝ (Fin d), volume.real {w : W | c + (w : EuclideanSpace ℝ (Fin d)) ∈ D} ≤ H := by
  obtain ⟨x,τ,G,h⟩ := f.history
  let I := S.filter fun j => k ∈ G j
  obtain ⟨b,hb,hb'⟩ := h.directions (I := I) (filter_subset _ _)
  have card : Fintype.card I = a k := (Fintype.card_coe I).trans (h.count k)
  have gram : (t ^ Fintype.card I) ^ 2 ≤
      (Matrix.gram ℝ (fun j => (E k).toEuclideanLin (b j))).det := by
    simp only [card,hb']
    exact (h.grams ht.le).2 k
  simpa only [card,f.dimension] using gram_volume_bounds W (E k).toEuclideanLin D b hb ht gram hR hρ hD

end PachSelection
