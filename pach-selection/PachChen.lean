module

public import PachInradius
public import PachGramVolume
public import PachRankOne

/-! # Simultaneous Steiner comparison for the maximum determinant -/

@[expose] public section
namespace PachSelection

open Matrix Module Metric Filter Topology MeasureTheory Real
open scoped InnerProductSpace Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def columnFrame (B : OrthonormalBasis ι ℝ V) (x : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j => B.repr (x j) i

omit [FiniteDimensional ℝ V] in
theorem gram_det_columnFrame (B : OrthonormalBasis ι ℝ V) (x : ι → V) :
    (Matrix.gram ℝ x).det = (columnFrame B x).det ^ 2 := by
  rw [gram_eq_conjTranspose_mul B, conjTranspose_eq_transpose_of_trivial, det_mul, det_transpose, sq]
  rfl

/-- Determinants of the two endpoint choices average to the centered one
    after reflecting the second choice. All row displacements are parallel. -/
theorem steiner_gram_bound (B : OrthonormalBasis ι ℝ V) (u : V) {K : ι → Set V} {M : ℝ}
    (h : ∀ x : ι → V, (∀ i, x i ∈ K i) → (Matrix.gram ℝ x).det ≤ M) :
    ∀ x : ι → V, (∀ i, x i ∈ steiner (ℝ ∙ u) (K i)) → (Matrix.gram ℝ x).det ≤ M := by
  intro x hx
  choose v hv h₁ h₂ using hx
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hv i)
  let R := (ℝ ∙ u)ᗮ.reflection
  have hp := h (fun i => x i + v i) h₁
  have hm := h (fun i => R (x i) + v i) h₂
  have he : Matrix.gram ℝ (fun i => R (x i) + v i) = Matrix.gram ℝ (fun i => x i - v i) := by
    have he' (i) : R (x i) + v i = R (x i - v i) := by
      rw [map_sub, show R (v i) = -v i from
        Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg (hv i), sub_neg_eq_add]
    ext i j
    rw [gram_apply, he', he', R.inner_map_map, gram_apply]
  let X := columnFrame B x
  let Y := vecMulVec (B.repr u).ofLp c
  have hp' : columnFrame B (fun i => x i + v i) = X + Y := by
    ext i j
    simp only [columnFrame, X, Y, of_apply, Matrix.add_apply, vecMulVec_apply, ← hc j,
      map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hm' : columnFrame B (fun i => x i - v i) = X + (-1 : ℝ) • Y := by
    ext i j
    simp only [columnFrame, X, Y, of_apply, Matrix.add_apply, vecMulVec_apply, ← hc j,
      map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_one_smul,
      Matrix.neg_apply, ← sub_eq_add_neg, mul_comm]
  rw [gram_det_columnFrame B, hp'] at hp
  rw [he, gram_det_columnFrame B, hm', show (X + (-1 : ℝ) • Y).det =
    X.det + -1 * ((X + Y).det - X.det) from det_rankOne_affine X _ _ _] at hm
  rw [gram_det_columnFrame B]
  change X.det ^ 2 ≤ M
  linarith only [hp, hm, sq_nonneg ((X + Y).det - X.det)]

variable [MeasurableSpace V] [BorelSpace V]

/-- A compact convex set containing zero reaches any radius certified by
    its volume. This is used on one color at a time. -/
theorem reaches_volume_radius {K : Set V} (hk : IsCompact K) (hf : Convex ℝ K)
    (hz : (0 : V) ∈ K) (hd : 0 < finrank ℝ V) {R : ℝ} (hR : 0 < R)
    (hvol : ballKappa (finrank ℝ V) * R ^ finrank ℝ V ≤ volume.real K) :
    ∃ z ∈ K, ‖z‖ = R := by
  obtain ⟨w, hw, hmax⟩ := hk.exists_isMaxOn ⟨_, hz⟩ continuous_norm.continuousOn
  have hsub : K ⊆ closedBall 0 ‖w‖ := fun z h => mem_closedBall_zero_iff.mpr (hmax h)
  have h := hvol.trans (measureReal_mono hsub measure_closedBall_lt_top.ne)
  rw [volume_real_closedBall_eq_kappa _ (norm_nonneg _)] at h
  have hr : R ≤ ‖w‖ := by
    by_contra! hlt
    exact h.not_gt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) hd.ne')
      (ballKappa_pos hd))
  have hw' := hR.trans_le hr
  exact ⟨(R / ‖w‖) • w, hf.smul_mem_of_zero_mem hz hw
    ⟨(div_pos hR hw').le, (div_le_one hw').mpr hr⟩, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hw'), div_mul_cancel₀ _ hw'.ne']⟩

/-- Symmetrize all colors in every step. Each extra inradius constraint is
    preserved while the next one is being established. -/
theorem simultaneous_steiner_balls (P : (ι → Set V) → Prop)
    (hstep : ∀ L u, u ≠ (0 : V) → P L → P (fun i => steiner (ℝ ∙ u) (L i)))
    (K : ι → Set V) (hP : P K) (hk : ∀ i, IsCompact (K i)) (hf : ∀ i, Convex ℝ (K i))
    (hz : ∀ i, (0 : V) ∈ interior (K i)) (hd : 0 < finrank ℝ V)
    (R r : ι → ℝ) (hR : ∀ i, 0 < R i) (hr : ∀ i, r i < R i)
    (hvol : ∀ i, ballKappa (finrank ℝ V) * R i ^ finrank ℝ V ≤ volume.real (K i)) :
    ∃ L, P L ∧ ∀ i, closedBall 0 (r i) ⊆ L i := by
  let Q (S : Finset ι) (L : ι → Set V) := P L ∧
    (∀ i, IsCompact (L i) ∧ Convex ℝ (L i) ∧ (0 : V) ∈ interior (L i) ∧
      volume (L i) = volume (K i)) ∧ ∀ i ∈ S, closedBall 0 (r i) ⊆ L i
  have build (S : Finset ι) : ∃ L, Q S L := by
    induction S using Finset.induction_on with
    | empty => exact ⟨K, hP, fun i => ⟨hk i, hf i, hz i, rfl⟩, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨L, hL⟩ := ih
      let A := fun U : Set V => ∃ L, Q S L ∧ L i = U
      have ha (U : Set V) (u : V) (hu : u ≠ 0) (hU : A U) : A (steiner (ℝ ∙ u) U) := by
        obtain ⟨T, hT, rfl⟩ := hU
        let W := ℝ ∙ u
        refine ⟨_, ⟨hstep T u hu hT.1, ?_, fun j hj => steiner_ball W (hT.2.2 j hj)⟩, rfl⟩
        intro j
        obtain ⟨hc, hcv, h₀, hv⟩ := hT.2.1 j
        exact ⟨steiner_compact W hc, steiner_convex W hcv,
          (steiner_interior W hcv h₀ (by rw [map_zero]; exact interior_subset h₀)).1,
          (steiner_volume W (finrank_span_singleton hu) hc hcv).trans hv⟩
      have hreach : ∀ U, A U → (0 : V) ∈ U → ∃ z ∈ U, ‖z‖ = R i := by
        rintro _ ⟨T, hT, rfl⟩ h₀
        obtain ⟨hc, hcv, _, hv⟩ := hT.2.1 i
        apply reaches_volume_radius hc hcv h₀ hd (hR i)
        simpa only [measureReal_def, hv] using hvol i
      have hcv : ∀ U, A U → Convex ℝ U := by
        rintro _ ⟨T, hT, rfl⟩
        exact (hT.2.1 i).2.1
      obtain ⟨_, ⟨T, hT, rfl⟩, hnew⟩ := steiner_inradius A ha hcv hreach
        (show A (L i) from ⟨L, hL, rfl⟩) (hL.2.1 i).2.2.1 (hr i)
      refine ⟨T, hT.1, hT.2.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      exact hT.2.2 j hj
  obtain ⟨L, hL⟩ := build Finset.univ
  exact ⟨L, hL.1, fun i => hL.2.2 i (Finset.mem_univ _)⟩

/-- Chen's simultaneous determinant comparison in any Euclidean coordinate
    system. In particular the dimension can be that of a projected body. -/
theorem exists_steiner_gram (K : ι → Set V)
    (hd : 0 < finrank ℝ V) (hcard : Fintype.card ι = finrank ℝ V)
    (hk : ∀ i, IsCompact (K i)) (hf : ∀ i, Convex ℝ (K i))
    (hz : ∀ i, (0 : V) ∈ interior (K i)) :
    ∃ x : ι → V, (∀ i, x i ∈ K i) ∧
      exp ((∑ i, log (volume.real (K i) / ballKappa (finrank ℝ V))) / finrank ℝ V) ^ 2 ≤
        (Matrix.gram ℝ x).det := by
  let n := finrank ℝ V
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hd
  have hn' := ballKappa_pos hd
  let B : OrthonormalBasis ι ℝ V := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivFinOfCardEq hcard).symm
  let R := fun i => exp (log (volume.real (K i) / ballKappa n) / n)
  have hR (i) : 0 < R i := exp_pos _
  have hvol (i) : ballKappa n * R i ^ n ≤ volume.real (K i) := by
    have hv : 0 < volume.real (K i) :=
      ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0, hz i⟩).ne'
        (hk i).measure_lt_top.ne
    unfold R
    rw [← exp_nat_mul, mul_div_cancel₀ _ hn.ne', exp_log (div_pos hv hn'), mul_div_cancel₀ _ hn'.ne']
  let T := Set.univ.pi K
  have ht : T.Nonempty := ⟨0, fun i _ => interior_subset (hz i)⟩
  have hcont : Continuous (fun x : ι → V => (Matrix.gram ℝ x).det) := by
    apply Continuous.matrix_det
    refine continuous_matrix fun i j => ?_
    simp only [gram_apply]
    fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_univ_pi hk).exists_isMaxOn ht hcont.continuousOn
  refine ⟨x, fun i => hx i (Set.mem_univ _), ?_⟩
  let P := fun L : ι → Set V => ∀ y : ι → V, (∀ i, y i ∈ L i) →
    (Matrix.gram ℝ y).det ≤ (Matrix.gram ℝ x).det
  have hp : P K := fun _ hy => hmax (fun i _ => hy i)
  have hstep : ∀ L u, u ≠ (0 : V) → P L → P (fun i => steiner (ℝ ∙ u) (L i)) :=
    fun _ u _ h => steiner_gram_bound B u h
  have hrprod : (∏ i, R i) =
      exp ((∑ i, log (volume.real (K i) / ballKappa n)) / n) := by
    rw [Finset.sum_div, Real.exp_sum]
  rw [← hrprod]
  let f : ℝ → ℝ := fun t => (∏ i, t * R i) ^ 2
  have hlim : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 ((∏ i, R i) ^ 2)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa only [f, one_mul] using (hc.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hpos
  obtain ⟨L, hL, hb⟩ := simultaneous_steiner_balls P hstep K hp hk hf hz hd R
    (fun i => t * R i) hR (fun i => mul_lt_of_lt_one_left (hR i) ht) hvol
  have ht' : 0 ≤ t := le_of_lt hpos
  let y : ι → V := fun i => (t * R i) • B i
  have hy (i) : y i ∈ L i := hb i (mem_closedBall_zero_iff.mpr (by
    rw [show y i = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht' (hR i).le), B.orthonormal.1 i, mul_one]))
  have hdiag : columnFrame B y = diagonal (fun i => t * R i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [columnFrame, y, B.repr_self]
    · simp [columnFrame, y, B.repr_self, hij]
  have h := hL y hy
  rw [gram_det_columnFrame B, hdiag, det_diagonal] at h
  exact h

end PachSelection
