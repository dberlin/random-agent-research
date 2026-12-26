module

public import PachGramVolume

/-! Thin directions for regularized second moments, §7.3. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp MeasureTheory Metric
open scoped Pointwise InnerProductSpace

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {b : ℝ}

/-- A positive ridge permits singular moments, and the cutoff is strict. -/
theorem thinProjector_le_regularized_inv (hH : H.PosSemidef) (hb : 0 < b) :
    ((2 * b) • (H + b • 1)⁻¹ - thinProjector hH.isHermitian b).PosSemidef := by
  let e := hH.isHermitian.eigenvalues
  let f := fun i => if e i < b then (1 : ℝ) else 0
  let g := fun i => (e i + b)⁻¹
  let U : Matrix (Fin d) (Fin d) ℝ := hH.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hd : U * diagonal e * Uᴴ = H := by
    have hs := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hs
    exact hs.symm
  have hp (i) : 0 < e i + b := add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg i) hb
  have he : U * diagonal (fun i => e i + b) * Uᴴ = H + b • 1 := by
    have he' : diagonal (fun i => e i + b) = diagonal e + b • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1
      ext i
      simp
    rw [he', mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hv, hd]
  have hi : (H + b • 1)⁻¹ = U * diagonal g * Uᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, mul_one,
      Matrix.mul_assoc U, diagonal_mul_diagonal]
    have eq : (fun i => (e i + b) * g i) = fun _ => 1 :=
      funext fun i => mul_inv_cancel₀ (hp i).ne'
    rw [eq, diagonal_one, mul_one, hv]
  have h : ((2 * b) • diagonal g - diagonal f).PosSemidef := by
    rw [← diagonal_smul, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ 2 * b * (e i + b)⁻¹ - f i
    rw [sub_nonneg, ← div_eq_mul_inv, le_div_iff₀ (hp i)]
    unfold f
    split <;> linarith
  have h' := h.mul_mul_conjTranspose_same U
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h'
  rw [hi]
  exact h'

private theorem regularized_posDef (hH : H.PosSemidef) (hb : 0 < b) :
    (H + b • 1).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hb).add_posSemidef hH

theorem regularized_moment_trace_le (hH : H.PosSemidef) (hb : 0 < b) :
    (H * (H + b • 1)⁻¹).trace ≤ d := by
  have h := regularized_posDef hH hb
  have he := congrArg Matrix.trace (Matrix.mul_nonsing_inv (H + b • 1) (isUnit_iff_ne_zero.mpr h.det_pos.ne'))
  rw [add_mul, Matrix.smul_mul, one_mul, trace_add, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin] at he
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hb.le h.posSemidef.inv.trace_nonneg)) he.le

/-- The first variation at the identity. Only the identity permutation can
    fix all but at most one coordinate in the Leibniz expansion. -/
private theorem hasDerivAt_det_identity (B : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  let p := fun (σ : Equiv.Perm (Fin d)) (i : Fin d) (t : ℝ) =>
    (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * B (σ i) i
  let s := fun σ : Equiv.Perm (Fin d) => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hp (σ i) : HasDerivAt (p σ i) (B (σ i) i) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (B (σ i) i)).const_add
      ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i))
  let q := fun σ : Equiv.Perm (Fin d) =>
    s σ * ∑ i, (∏ j ∈ univ.erase i, p σ j 0) • B (σ i) i
  have hq (σ) : HasDerivAt (fun t => s σ * ∏ i, p σ i t) (q σ) 0 :=
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hp σ i)).const_mul (s σ)
  have hs : ∑ σ, q σ = B.trace := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [q, p, s, Matrix.trace, Matrix.diag, Matrix.one_apply, Equiv.Perm.one_apply]
    · intro σ _ hσ
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one hσ) i
      have hj' := Equiv.Perm.mem_support.mp hj
      have hzero : p σ j 0 = 0 := by simp [p, Matrix.one_apply, hj']
      rw [prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ j⟩) hzero, zero_smul]
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hs]
  exact HasDerivAt.fun_sum (fun σ _ => hq σ)

open Filter Topology in
/-- Maximality along the segment to a single atom suffices. -/
theorem regularized_moment_directional (hH : H.PosSemidef) (hb : 0 < b)
    (y : EuclideanSpace ℝ (Fin d))
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • H + t • vecMulVec y.ofLp y.ofLp + b • 1).det ≤ (H + b • 1).det) :
    y.ofLp ⬝ᵥ (H + b • 1)⁻¹ *ᵥ y.ofLp ≤ (H * (H + b • 1)⁻¹).trace := by
  let M := H + b • 1
  let Y := vecMulVec y.ofLp y.ofLp
  let B := (Y - H) * M⁻¹
  have hM : 0 < M.det := (regularized_posDef hH hb).det_pos
  have he (t : ℝ) : (1 + t • B) * M = (1 - t) • H + t • Y + b • 1 := by
    unfold B
    rw [add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.ne'), mul_one]
    unfold M
    module
  have htrace : B.trace ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_det_identity B).tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simp only [zero_add, zero_smul, add_zero, det_one, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    apply sub_nonpos.mpr
    apply le_of_mul_le_mul_right _ hM
    rw [← Matrix.det_mul, he, one_mul]
    exact hmax t ⟨ht.1.le, ht.2⟩
  unfold B Y M at htrace
  rw [sub_mul, trace_sub, trace_mul_comm (vecMulVec _ _), mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm, sub_nonpos] at htrace
  exact htrace

/-- Carathéodory's theorem reduces compactness to a finite union of
    images of compact spaces of weighted tuples. -/
private theorem compact_moment_hull {T : Set (Matrix (Fin d) (Fin d) ℝ)} (hT : IsCompact T) :
    IsCompact (convexHull ℝ T) := by
  let N := Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ) + 2
  let W := fun n : ℕ => {w : Fin n → ℝ | ∀ i, w i ∈ Set.Icc (0 : ℝ) 1} ∩
    {w | ∑ i, w i = 1}
  let Z := fun n : ℕ => {z : Fin n → Matrix (Fin d) (Fin d) ℝ | ∀ i, z i ∈ T}
  let F := fun (n : ℕ) (p : (Fin n → ℝ) × (Fin n → Matrix (Fin d) (Fin d) ℝ)) =>
    ∑ i, p.1 i • p.2 i
  have eq : convexHull ℝ T = ⋃ n : Fin N, F n '' (W n ×ˢ Z n) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, fi, z, w, hz, ha, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have ne : Nonempty ι := by
        by_contra! hempty
        simp at hsum
      have bound : Fintype.card ι < N := by
        rw [← ha.finrank_vectorSpan_add_one]
        exact Nat.lt_succ_of_le (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine ⟨⟨Fintype.card ι, bound⟩, ⟨w ∘ e, z ∘ e⟩, ⟨⟨?_, (e.sum_comp w).trans hsum⟩,
        fun i => hz ⟨e i, rfl⟩⟩, (e.sum_comp (fun i => w i • z i)).trans hcomb⟩
      intro i
      exact ⟨(hw _).le, (single_le_sum (fun i _ => (hw i).le) (mem_univ (e i))).trans hsum.le⟩
    · rintro ⟨n, ⟨w,z⟩, ⟨⟨hw,hs⟩,hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z (fun i => (hw i).1) hs hz rfl
  rw [eq]
  refine isCompact_iUnion fun n => ?_
  have hw : IsCompact (W n) := (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hz : IsCompact (Z n) := isCompact_pi_infinite (fun _ => hT)
  exact (hw.prod hz).image (by unfold F; fun_prop)

/-- An actual log-determinant maximizer in the convex hull of the rank-one
    moments, together with its directional inequality for *all* points of `K`. -/
theorem exists_regularized_moment (hb : 0 < b) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hc : IsCompact K) (hne : K.Nonempty) :
    let T := (fun y : EuclideanSpace ℝ (Fin d) => vecMulVec y.ofLp y.ofLp) '' K
    ∃ H ∈ convexHull ℝ T, H.PosSemidef ∧
      IsMaxOn (fun A => Real.log (A + b • 1).det) (convexHull ℝ T) H ∧
      ∀ y ∈ K, y.ofLp ⬝ᵥ (H + b • 1)⁻¹ *ᵥ y.ofLp ≤ (H * (H + b • 1)⁻¹).trace := by
  intro T
  have hT : IsCompact T := hc.image (by
    refine continuous_matrix fun i j => ?_
    simp only [vecMulVec_apply]
    fun_prop)
  have hn : (convexHull ℝ T).Nonempty := convexHull_nonempty_iff.mpr (hne.image _)
  have hp : convexHull ℝ T ⊆ {A | A.PosSemidef} := by
    apply convexHull_min
    · rintro _ ⟨y, _, rfl⟩
      simpa only [Set.mem_ofPred_eq, star_trivial] using posSemidef_vecMulVec_self_star y.ofLp
    · intro A hA B hB a c ha hc _
      exact (Matrix.PosSemidef.smul hA ha).add (Matrix.PosSemidef.smul hB hc)
  obtain ⟨A, hA, hmax⟩ := (compact_moment_hull hT).exists_isMaxOn hn
    (f := fun A => (A + b • 1).det) (Continuous.matrix_det (by fun_prop)).continuousOn
  refine ⟨A, hA, hp hA, ?_, ?_⟩
  · intro B hB
    exact Real.log_le_log (regularized_posDef (hp hB) hb).det_pos (hmax hB)
  · intro y hy
    apply regularized_moment_directional (hp hA) hb y
    intro t ht
    exact hmax ((convex_convexHull ℝ T) hA (subset_convexHull ℝ T ⟨y, hy, rfl⟩)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))

/-- The directional inequality is for the unscaled moment. The same `b = η/d`
    is used for regularization and for the actual spectral cut. -/
theorem thinProjector_norm_le (hH : H.PosSemidef) (hb : 0 < b)
    (y : EuclideanSpace ℝ (Fin d))
    (hy : y.ofLp ⬝ᵥ (H + b • 1)⁻¹ *ᵥ y.ofLp ≤ (H * (H + b • 1)⁻¹).trace) :
    ‖(thinProjector hH.isHermitian b).toEuclideanLin y‖ ≤ √(2 * b * d) := by
  let P := thinProjector hH.isHermitian b
  obtain ⟨hp, hi, _, _⟩ := thinProjector_spec hH b
  have h := (thinProjector_le_regularized_inv hH hb).dotProduct_mulVec_nonneg y.ofLp
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at h
  apply Real.le_sqrt_of_sq_le
  change ‖toLp 2 (P *ᵥ y.ofLp)‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
    dotProduct_mulVec, ← mulVec_transpose, hp.isHermitian.isSymm.eq, mulVec_mulVec, hi,
    dotProduct_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (hy.trans (regularized_moment_trace_le hH hb))
    (by positivity))

/-- The exact two radii needed by `ForcedRows.volume_bounds` on the Minkowski sum. -/
theorem thinProjector_enlargement_bounds (hd : 0 < d) (hH : H.PosSemidef)
    {x : ℝ} (hx : 0 ≤ x) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : ∀ y ∈ K, ‖y‖ ≤ 1)
    (hopt : let M := H + (Real.exp (-x / 8) / d) • 1
            ∀ y ∈ K, y.ofLp ⬝ᵥ M⁻¹ *ᵥ y.ofLp ≤ (H * M⁻¹).trace) :
    ∀ y ∈ K + closedBall 0 (Real.exp (-x)), ‖y‖ ≤ 1 + Real.exp (-x) ∧
      ‖(thinProjector hH.isHermitian (Real.exp (-x / 8) / d)).toEuclideanLin y‖ ≤
        3 * Real.exp (-x / 16) := by
  let b := Real.exp (-x / 8) / d
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : 0 < b := by unfold b; positivity
  let P := thinProjector hH.isHermitian b
  obtain ⟨hp, hi, _, _⟩ := thinProjector_spec hH b
  have hP : IsStarProjection P := ⟨hi, hp.isHermitian.eq⟩
  rintro _ ⟨y, hy, z, hz, rfl⟩
  rw [mem_closedBall, dist_zero_right] at hz
  refine ⟨(norm_add_le _ _).trans (add_le_add (hK y hy) hz), ?_⟩
  have hz' : ‖P.toEuclideanLin z‖ ≤ ‖z‖ := by
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin, projector_eq_starProjection hP]
    exact Submodule.norm_starProjection_apply_le _ _
  have he : √(2 * b * d) ≤ 2 * Real.exp (-x / 16) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * (-x / 16) = -x / 8 by ring]
    unfold b
    rw [mul_assoc, div_mul_cancel₀ _ hd'.ne']
    linarith only [Real.exp_pos (-x / 8)]
  rw [map_add]
  refine (norm_add_le _ _).trans ((add_le_add
    ((thinProjector_norm_le hH hb y (hopt y hy)).trans he)
    (hz'.trans (hz.trans (Real.exp_le_exp.mpr (show -x ≤ -x / 16 by linarith))))).trans ?_)
  exact le_of_eq (by ring)

variable {ι : Fin d → Type*} {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
    {t : ℝ} {S : Finset (Fin d)} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {a : Fin d → ℕ}

theorem ForcedRows.thin_volume_bounds {A : Fin d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).PosSemidef) {x : ℝ} (hx : 0 ≤ x)
    (f : ForcedRows w v (fun i => thinProjector (hA i).isHermitian (Real.exp (-x / 8) / d)) t S W a)
    (ht : 0 < t) (k : Fin d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : ∀ y ∈ K, ‖y‖ ≤ 1)
    (hopt : let M := A k + (Real.exp (-x / 8) / d) • 1
            ∀ y ∈ K, y.ofLp ⬝ᵥ M⁻¹ *ᵥ y.ofLp ≤ (A k * M⁻¹).trace) :
    let D := K + closedBall 0 (Real.exp (-x))
    let n := S.card - a k
    let F := ballKappa n * (1 + Real.exp (-x)) ^ n * ballKappa (a k) *
      (3 * Real.exp (-x / 16) / t) ^ a k
    volume.real D ≤ F * volume.real (Wᗮ.orthogonalProjectionOnto '' D) ∧
      ∀ c : EuclideanSpace ℝ (Fin d), volume.real {u : W | c + (u : EuclideanSpace ℝ (Fin d)) ∈ D} ≤ F :=
  f.volume_bounds ht k _ (by positivity) (by positivity)
    (thinProjector_enlargement_bounds (Nat.zero_lt_of_lt k.isLt) (hA k) hx K hK hopt)

/-- Choose all optimizers first. The very same matrices work in the
    forced-row construction and in the bounds for every resulting span. -/
theorem exists_thin_moments {x : ℝ} (hx : 0 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1) :
    let b := Real.exp (-x / 8) / d
    ∃ A : Fin d → Matrix (Fin d) (Fin d) ℝ, ∃ hA : ∀ k, (A k).PosSemidef,
      let E := fun k => thinProjector (hA k).isHermitian b
      ∀ k, let T := (fun y : EuclideanSpace ℝ (Fin d) => vecMulVec y.ofLp y.ofLp) '' K k
           let D := K k + closedBall 0 (Real.exp (-x))
           A k ∈ convexHull ℝ T ∧
           IsMaxOn (fun B => Real.log (B + b • 1).det) (convexHull ℝ T) (A k) ∧
           (∀ y ∈ D, ‖y‖ ≤ 1 + Real.exp (-x) ∧
             ‖(E k).toEuclideanLin y‖ ≤ 3 * Real.exp (-x / 16)) ∧
           ∀ {t : ℝ} {S W a}, ForcedRows w v E t S W a → 0 < t →
             let n := S.card - a k
             let F := ballKappa n * (1 + Real.exp (-x)) ^ n * ballKappa (a k) *
               (3 * Real.exp (-x / 16) / t) ^ a k
             volume.real D ≤ F * volume.real (Wᗮ.orthogonalProjectionOnto '' D) ∧
               ∀ c : EuclideanSpace ℝ (Fin d),
                 volume.real {u : W | c + (u : EuclideanSpace ℝ (Fin d)) ∈ D} ≤ F := by
  intro b
  have hb (k : Fin d) : 0 < b := by
    have hd := Nat.zero_lt_of_lt k.isLt
    unfold b
    positivity
  choose A hmem hA hmax hopt using fun k => exists_regularized_moment (hb k) (K k) (hc k) (hn k)
  refine ⟨A, hA, fun k => ⟨hmem k, hmax k, ?_, ?_⟩⟩
  · exact thinProjector_enlargement_bounds (Nat.zero_lt_of_lt k.isLt) (hA k) hx (K k) (hK k) (hopt k)
  · intro t S W a f ht
    exact f.thin_volume_bounds hA hx ht k (K k) (hK k) (hopt k)

end PachSelection
