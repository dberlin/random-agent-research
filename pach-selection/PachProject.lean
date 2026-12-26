module

public import PachMoments
public import PachDefect
public import PachRecovery

/-! Forced rows in §7.3: intersect with the orthogonal complement of the old
span, then project the large spectral subspace into this intersection. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp Module
open scoped InnerProductSpace

variable {N : Type*} [Fintype N] [DecidableEq N]
  {E L V : Matrix N N ℝ}

local notation "opM" => toEuclideanCLM (n := N) (𝕜 := ℝ)

/-- Orthogonal projection in the coordinates used by the row moments. -/
noncomputable def subspaceProjector (S : Submodule ℝ (EuclideanSpace ℝ N)) : Matrix N N ℝ :=
  (opM).symm S.starProjection

theorem toEuclideanCLM_subspaceProjector (S : Submodule ℝ (EuclideanSpace ℝ N)) :
    opM (subspaceProjector S) = S.starProjection :=
  (opM).apply_symm_apply _

theorem subspaceProjector_isStarProjection (S : Submodule ℝ (EuclideanSpace ℝ N)) :
    IsStarProjection (subspaceProjector S) := by
  have hinj : Function.Injective (opM) := (opM).injective
  have h := isStarProjection_starProjection (U := S)
  refine ⟨hinj ?_, hinj ?_⟩
  · rw [map_mul, toEuclideanCLM_subspaceProjector, h.isIdempotentElem.eq]
  · rw [map_star, toEuclideanCLM_subspaceProjector, h.isSelfAdjoint.star_eq]

theorem range_subspaceProjector (S : Submodule ℝ (EuclideanSpace ℝ N)) :
    LinearMap.range (subspaceProjector S).toEuclideanLin = S := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_subspaceProjector,
    Submodule.range_starProjection]

theorem projector_eq_starProjection (hE : IsStarProjection E) :
    opM E = (LinearMap.range E.toEuclideanLin).starProjection := by
  obtain ⟨_, he⟩ := isStarProjection_iff_eq_starProjection_range.mp (hE.map opM)
  exact he

theorem projector_trace_eq_finrank (hE : IsStarProjection E) :
    E.trace = (finrank ℝ (LinearMap.range E.toEuclideanLin) : ℝ) := by
  have hi := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
    (hE.map opM)).isIdempotentElem
  rw [coe_toEuclideanCLM_eq_toEuclideanLin] at hi
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hi).trace,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun N ℝ).toBasis,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

theorem trace_subspaceProjector (S : Submodule ℝ (EuclideanSpace ℝ N)) :
    (subspaceProjector S).trace = finrank ℝ S := by
  rw [projector_trace_eq_finrank (subspaceProjector_isStarProjection S),
    range_subspaceProjector]

/-- The subspace `E'` available after removing the previously selected span. -/
noncomputable def availableSpace (E V : Matrix N N ℝ) : Submodule ℝ (EuclideanSpace ℝ N) :=
  LinearMap.range E.toEuclideanLin ⊓ (LinearMap.range V.toEuclideanLin)ᗮ

/-- The image of the large spectral subspace under the projection onto `E'`.
It need not be the intersection of the two spaces. -/
noncomputable def forcedSpace (E L V : Matrix N N ℝ) : Submodule ℝ (EuclideanSpace ℝ N) :=
  (LinearMap.range L.toEuclideanLin).map (availableSpace E V).starProjection.toLinearMap

noncomputable def forcedProjector (E L V : Matrix N N ℝ) : Matrix N N ℝ :=
  subspaceProjector (forcedSpace E L V)

theorem forcedSpace_le (E L V : Matrix N N ℝ) : forcedSpace E L V ≤ availableSpace E V := by
  rintro _ ⟨x, _, rfl⟩
  exact Submodule.starProjection_apply_mem _ x

theorem forcedProjector_range (E L V : Matrix N N ℝ) :
    LinearMap.range (forcedProjector E L V).toEuclideanLin ≤ LinearMap.range E.toEuclideanLin ∧
    LinearMap.range (forcedProjector E L V).toEuclideanLin ≤ (LinearMap.range V.toEuclideanLin)ᗮ := by
  rw [forcedProjector, range_subspaceProjector]
  exact le_inf_iff.mp (forcedSpace_le E L V)

theorem forcedProjector_isStarProjection (E L V : Matrix N N ℝ) :
    IsStarProjection (forcedProjector E L V) := subspaceProjector_isStarProjection _

/-- On the range of `L` projection to its image agrees with projection to `E'`. -/
theorem forcedProjector_mul (E L V : Matrix N N ℝ) :
    forcedProjector E L V * L = subspaceProjector (availableSpace E V) * L := by
  apply (show Function.Injective (opM) from (opM).injective)
  rw [map_mul, map_mul, forcedProjector, toEuclideanCLM_subspaceProjector,
    toEuclideanCLM_subspaceProjector]
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨opM L x, LinearMap.mem_range_self L.toEuclideanLin x, rfl⟩
  · exact Submodule.orthogonal_le (forcedSpace_le E L V)
      (Submodule.sub_starProjection_mem_orthogonal _)

theorem forcedProjector_trace_le (hL : IsStarProjection L) (E V : Matrix N N ℝ) :
    (forcedProjector E L V).trace ≤ L.trace := by
  rw [forcedProjector, trace_subspaceProjector, projector_trace_eq_finrank hL]
  exact Nat.cast_le.mpr (Submodule.finrank_map_le _ _)

omit [DecidableEq N] in
private theorem projector_psd (hE : IsStarProjection E) : E.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self E
  rwa [← star_eq_conjTranspose, hE.isSelfAdjoint.star_eq, hE.isIdempotentElem.eq] at h

private theorem projector_sub_psd (hE : IsStarProjection E)
    {S : Submodule ℝ (EuclideanSpace ℝ N)} (hs : S ≤ LinearMap.range E.toEuclideanLin) :
    (E - subspaceProjector S).PosSemidef := by
  let Q := subspaceProjector S
  have hQ := subspaceProjector_isStarProjection S
  have hqe : Q * E = Q := by
    apply (show Function.Injective (opM) from (opM).injective)
    unfold Q
    rw [map_mul, projector_eq_starProjection hE, toEuclideanCLM_subspaceProjector]
    exact Submodule.starProjection_comp_starProjection_of_le hs
  have heq := congrArg star hqe
  rw [star_mul, hE.isSelfAdjoint.star_eq, show star Q = Q from hQ.isSelfAdjoint.star_eq] at heq
  have h := (projector_psd hE).mul_mul_conjTranspose_same (1 - Q)
  rw [← star_eq_conjTranspose, hQ.one_sub.isSelfAdjoint.star_eq, sub_mul, one_mul, hqe,
    mul_sub, mul_one, sub_mul, heq, hQ.isIdempotentElem.eq, sub_self, sub_zero] at h
  exact h

/-- Intersecting with the old span's orthogonal complement costs at most its
rank. This holds without any commutation between the projections. -/
theorem availableSpace_trace_loss (hE : IsStarProjection E) (hV : IsStarProjection V) :
    E.trace - (subspaceProjector (availableSpace E V)).trace ≤ V.trace := by
  rw [trace_subspaceProjector, projector_trace_eq_finrank hE, projector_trace_eq_finrank hV,
    sub_le_iff_le_add, availableSpace]
  let A := LinearMap.range E.toEuclideanLin
  let W := LinearMap.range V.toEuclideanLin
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A Wᗮ
  have hub := Submodule.finrank_le (A ⊔ Wᗮ)
  have horth := Submodule.finrank_add_finrank_orthogonal W
  rw [← Nat.cast_add, Nat.cast_le]
  change finrank ℝ A ≤ finrank ℝ W + finrank ℝ ↥(A ⊓ Wᗮ)
  omega

theorem forcedProjector_mixed_trace_le (hE : IsStarProjection E) (hL : IsStarProjection L)
    (hV : IsStarProjection V) :
    (L * E).trace - V.trace ≤ (L * forcedProjector E L V).trace := by
  have hp := projector_sub_psd hE (show availableSpace E V ≤ _ from inf_le_left)
  have ha := (le_abs_self _).trans (projection_trace_loss_abs_le hp hL hL)
  rw [hL.isIdempotentElem.eq, mul_sub, trace_sub, trace_sub] at ha
  rw [trace_mul_comm L (forcedProjector E L V), forcedProjector_mul, trace_mul_comm _ L]
  linarith only [ha, availableSpace_trace_loss hE hV]

variable {I R : Type*} [Fintype I] [Nonempty I] [Fintype R]

/-- A lower bound for the average overlap with `L` suffices. The cost of
the old span and the second-moment deficit enter additively. -/
theorem exists_forced_projection_row {b δ : ℝ} (hb : 0 < b)
    (w : R → ℝ) (x : R → N → ℝ) (E : I → Matrix N N ℝ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1)
    (hE : ∀ i, IsStarProjection (E i)) (hL : IsStarProjection L) (hV : IsStarProjection V)
    {B : Matrix N N ℝ} (hB : B = ∑ r, w r • vecMulVec (x r) (x r))
    (hD : (b⁻¹ • 1 - B).PosSemidef) (hδ : (b⁻¹ • 1 - B).trace ≤ δ / b)
    (hl : 0 < L.trace) (hroom : V.trace + δ ≤ L.trace / 16)
    (havg : L.trace / 8 ≤ (∑ i, (L * E i).trace) / Fintype.card I) :
    ∃ r, 0 < w r ∧ Fintype.card I <
      1024 * (univ.filter fun i =>
        √(L.trace / b) / 32 ≤ ‖toLp 2 (forcedProjector (E i) L V *ᵥ x r)‖).card := by
  have hi : (0 : ℝ) < Fintype.card I := by positivity
  refine exists_simultaneous_projection_row_of_trace (div_pos hl hb) w x L
    (fun i => forcedProjector (E i) L V) hw hmass hL
    (fun i => forcedProjector_isStarProjection _ _ _) hB hD hδ le_rfl ?_ ?_
  · rw [div_le_iff₀ hi, mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (forcedProjector_trace_le hL (E i) V) hb.le
  · have hs := sum_le_sum (s := univ) fun i _ => forcedProjector_mixed_trace_le (hE i) hL hV
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
    rw [le_div_iff₀ hi] at havg
    rw [← Finset.sum_div, div_right_comm L.trace b 16, ← add_div,
      div_right_comm _ b (Fintype.card I : ℝ), div_le_div_iff_of_pos_right hb, le_div_iff₀ hi]
    linarith only [hs, havg, mul_le_mul_of_nonneg_left hroom hi.le]

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- The complementary cut keeps exactly the eigenvalues at least `a`. -/
noncomputable def largeProjector (hA : A.IsHermitian) (a : ℝ) := 1 - thinProjector hA a

theorem largeProjector_spec (hA : A.PosSemidef) (a : ℝ) :
    let L := largeProjector hA.isHermitian a
    IsStarProjection L ∧
      L.trace = ((univ.filter fun i =>
        a ≤ hA.isHermitian.eigenvalues (Tuple.sort hA.isHermitian.eigenvalues i)).card : ℝ) ∧
      a * L.trace ≤ (L * A).trace := by
  intro L
  obtain ⟨hp, hi, ht, hd⟩ := thinProjector_spec hA a
  have hP : IsStarProjection (thinProjector hA.isHermitian a) :=
    ⟨hi, hp.isHermitian.eq⟩
  have hL : IsStarProjection L := hP.one_sub
  refine ⟨hL, ?_, ?_⟩
  · dsimp only [L, largeProjector]
    rw [trace_sub, trace_one, ht, sub_eq_iff_eq_add]
    unfold weakCount
    rw [← Nat.cast_add]
    congr 1
    simpa only [not_le, card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
        (fun i => a ≤ hA.isHermitian.eigenvalues (Tuple.sort hA.isHermitian.eigenvalues i))).symm
  · have hn := (hd.mul_mul_conjTranspose_same L).trace_nonneg
    rw [trace_mul_cycle, ← star_eq_conjTranspose, hL.isSelfAdjoint.star_eq,
      hL.isIdempotentElem.eq, mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,
      show L * thinProjector hA.isHermitian a = 0 from hP.one_sub_mul_self, smul_zero,
      add_zero, trace_sub, trace_smul, smul_eq_mul, sub_nonneg] at hn
    exact hn

/-- The average of the thin projections supplies the overlap, with the
same cutoff and multiplicity convention as the pencil's second price. -/
theorem largeProjector_average (H : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ i, (H i).PosSemidef) (a : ℝ) :
    let E := fun i => thinProjector (hH i).isHermitian a
    let M := (d : ℝ)⁻¹ • ∑ i, E i
    ∃ hM : M.IsHermitian,
      let L := largeProjector hM (1 / 8)
      IsStarProjection L ∧ (∀ i, IsStarProjection (E i)) ∧
      L.trace = ((univ.filter fun i =>
        1 / 8 ≤ hM.eigenvalues (Tuple.sort hM.eigenvalues i)).card : ℝ) ∧
      L.trace / 8 ≤ (∑ i, (L * E i).trace) / d := by
  intro E M
  have hp (i) := thinProjector_spec (hH i) a
  have hM : M.PosSemidef := (posSemidef_sum univ fun i _ => (hp i).1).smul
    (show 0 ≤ (d : ℝ)⁻¹ by positivity)
  obtain ⟨hl, ht, hle⟩ := largeProjector_spec hM (1 / 8)
  refine ⟨hM.isHermitian, hl, fun i => ⟨(hp i).2.1, (hp i).1.isHermitian.eq⟩, ht, ?_⟩
  have he (L : Matrix (Fin d) (Fin d) ℝ) :
      (L * M).trace = (∑ i, (L * E i).trace) / d := by
    unfold M
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.mul_sum, trace_sum, div_eq_inv_mul]
  rw [he] at hle
  simpa only [div_eq_inv_mul, mul_one] using hle

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

/-- A full one-step choice from the remaining color laws. The selected row
has positive mass in an unused color, but good projections are counted among
*all* colors. `S` indexes the colors already used. -/
theorem exists_unused_forced_row (hd : 0 < d)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hmass : ∀ i, ∑ a, w i a ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htr : ∀ i, (rowMoment w v i).trace ≤ 1)
    {ε : ℝ} (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace)
    (E : Fin d → Matrix (Fin d) (Fin d) ℝ) {L V : Matrix (Fin d) (Fin d) ℝ}
    (hE : ∀ i, IsStarProjection (E i)) (hL : IsStarProjection L) (hV : IsStarProjection V)
    (hl : 0 < L.trace) (havg : L.trace / 8 ≤ (∑ i, (L * E i).trace) / d)
    (S : Finset (Fin d)) (hroom : V.trace + (S.card + ε) ≤ L.trace / 16) :
    ∃ i ∉ S, ∃ a, 0 < w i a ∧ d <
      1024 * (univ.filter fun k =>
        √(L.trace / d) / 32 ≤ ‖toLp 2 (forcedProjector (E k) L V *ᵥ v i a)‖).card := by
  let : NeZero d := ⟨hd.ne'⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let J := univ \ S
  let m := fun r : Σ i : J, ι i => (d : ℝ)⁻¹ * w r.1 r.2
  let x := fun r : Σ i : J, ι i => v r.1 r.2
  let B := (d : ℝ)⁻¹ • ∑ i ∈ J, rowMoment w v i
  have hm : ∀ r, 0 ≤ m r := fun r => mul_nonneg (inv_nonneg.mpr hd'.le) (hw _ _)
  have hmass' : ∑ r, m r ≤ 1 := by
    unfold m
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_coe_sort J (fun i => ∑ a, w i a), ← div_eq_inv_mul, div_le_one hd']
    calc
      _ ≤ ∑ _i ∈ J, (1 : ℝ) := sum_le_sum fun i _ => hmass i
      _ = (J.card : ℝ) := by simp
      _ ≤ d := Nat.cast_le.mpr (by simpa using card_le_univ J)
  have hB : B = ∑ r, m r • vecMulVec (x r) (x r) := by
    unfold B m x
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort J]
    simp only [rowMoment, Finset.smul_sum, mul_smul]
  have hpart : (∑ i ∈ J, rowMoment w v i) + ∑ i ∈ S, rowMoment w v i =
      ∑ i, rowMoment w v i := sum_sdiff (subset_univ S)
  have hcut : (∑ i ∈ S, rowMoment w v i).PosSemidef := by
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun a _ => ?_
    have hp : (vecMulVec (v i a) (v i a)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i a)
    exact hp.smul (hw i a)
  have hD : ((d : ℝ)⁻¹ • 1 - B).PosSemidef := by
    unfold B
    rw [← smul_sub]
    apply Matrix.PosSemidef.smul _ (inv_nonneg.mpr hd'.le)
    rw [← hpart, ← sub_sub] at hsum
    simpa only [sub_add_cancel] using hsum.add hcut
  have hδ : ((d : ℝ)⁻¹ • 1 - B).trace ≤ (S.card + ε) / d := by
    have hremoved : ∑ i ∈ S, (rowMoment w v i).trace ≤ S.card := by
      simpa using sum_le_sum (s := S) (fun i _ => htr i)
    rw [← trace_sum, ← hpart, trace_add, trace_sum, trace_sum] at htotal
    unfold B
    rw [← smul_sub, trace_smul, smul_eq_mul, ← div_eq_inv_mul, trace_sub, trace_one,
      Fintype.card_fin, trace_sum, div_le_div_iff_of_pos_right hd']
    linarith only [htotal, hremoved]
  obtain ⟨⟨i, a⟩, hpos, hgood⟩ :=
    exists_forced_projection_row hd' m x E hm hmass' hE hL hV hB hD hδ hl hroom
      (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hgood
  exact ⟨i, (mem_sdiff.mp i.prop).2, a,
    pos_of_mul_pos_right hpos (inv_nonneg.mpr hd'.le), hgood⟩

/-- The good projection controls both the residual length and, after
Gram–Schmidt normalization, the distance from every earlier projected vector.
The old span `W` is arbitrary and need not be invariant under `E`. -/
theorem forcedProjector_residual (hE : IsStarProjection E) (L : Matrix N N ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ N)) (x : N → ℝ) (hx : ‖toLp 2 x‖ ≤ 1) :
    let r := Wᗮ.starProjection (toLp 2 x)
    let t := ‖toLp 2 (forcedProjector E L (subspaceProjector W) *ᵥ x)‖
    t ≤ ‖r‖ ∧ ∀ y ∈ W.map E.toEuclideanLin,
      t ≤ ‖E.toEuclideanLin (NormedSpace.normalize r) - y‖ := by
  intro r t
  let T := forcedSpace E L (subspaceProjector W)
  have hT : T ≤ LinearMap.range E.toEuclideanLin ⊓ Wᗮ := by
    have h := forcedSpace_le E L (subspaceProjector W)
    rw [availableSpace, range_subspaceProjector] at h
    exact h
  have hcomp {U : Submodule ℝ (EuclideanSpace ℝ N)} (hu : T ≤ U) (z : EuclideanSpace ℝ N) :
      T.starProjection (U.starProjection z) = T.starProjection z :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hu) z
  have he : t = ‖T.starProjection r‖ := by
    change ‖opM (subspaceProjector T) (toLp 2 x)‖ = ‖T.starProjection (Wᗮ.starProjection _)‖
    rw [toEuclideanCLM_subspaceProjector, hcomp (hT.trans inf_le_right)]
  refine ⟨he.trans_le (T.norm_starProjection_apply_le r), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : T.starProjection z = 0 :=
    (T.starProjection_apply_eq_zero_iff).mpr
      (Submodule.orthogonal_le (hT.trans inf_le_right) (W.le_orthogonal_orthogonal hz))
  let u := NormedSpace.normalize r
  have hr : ‖r‖ ≤ 1 := (Wᗮ.norm_starProjection_apply_le _).trans hx
  have hs : ‖r‖ • T.starProjection u = T.starProjection r := by
    rw [← map_smul, NormedSpace.norm_smul_normalize]
  calc
    t = ‖r‖ * ‖T.starProjection u‖ := by
      rw [he, ← hs, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ ‖T.starProjection u‖ := mul_le_of_le_one_left (norm_nonneg _) hr
    _ = ‖T.starProjection (opM E u - opM E z)‖ := by
      rw [map_sub, projector_eq_starProjection hE, hcomp (hT.trans inf_le_left),
        hcomp (hT.trans inf_le_left), hz', sub_zero]
    _ ≤ _ := T.norm_starProjection_apply_le _

/-- One step of the simultaneous branch, with the paper's ceiling and
explicit error budget. The chosen row grows the span by one dimension and
gives a common lower bound for the projected Gram–Schmidt distances. -/
theorem exists_simultaneous_forced_step (hd : 0 < d)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hmass : ∀ i, ∑ a, w i a ≤ 1)
    (hv : ∀ i a, 0 < w i a → ‖toLp 2 (v i a)‖ ≤ 1)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    {ε : ℝ} (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32)
    (E : Fin d → Matrix (Fin d) (Fin d) ℝ) {L : Matrix (Fin d) (Fin d) ℝ}
    (hE : ∀ i, IsStarProjection (E i)) (hL : IsStarProjection L)
    (havg : L.trace / 8 ≤ (∑ i, (L * E i).trace) / d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (S : Finset (Fin d))
    (hW : finrank ℝ W ≤ S.card) (hj : S.card < ⌈L.trace / 64⌉₊) :
    ∃ i ∉ S, ∃ a, 0 < w i a ∧
      let x := toLp 2 (v i a)
      let r := Wᗮ.starProjection x
      let u := NormedSpace.normalize r
      let t := √(L.trace / d) / 32
      t ≤ ‖r‖ ∧ ‖u‖ = 1 ∧ u ∈ Wᗮ ∧
      finrank ℝ (W ⊔ Submodule.span ℝ {x} : Submodule ℝ (EuclideanSpace ℝ (Fin d))) =
        finrank ℝ W + 1 ∧
      ∃ G : Finset (Fin d), d < 1024 * G.card ∧
        ∀ k ∈ G, ∀ y ∈ W.map (E k).toEuclideanLin, t ≤ ‖(E k).toEuclideanLin u - y‖ := by
  have hj' := Nat.lt_ceil.mp hj
  have hl : 0 < L.trace := by linarith only [hj', Nat.cast_nonneg (α := ℝ) S.card]
  have hone : 1 ≤ L.trace := by
    rw [projector_trace_eq_finrank hL] at hl ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hl)
  have hroom : (subspaceProjector W).trace + (S.card + ε) ≤ L.trace / 16 := by
    rw [trace_subspaceProjector]
    linarith only [hj', hone, hε, Nat.cast_le (α := ℝ) |>.mpr hW]
  have htr (i) : (rowMoment w v i).trace ≤ 1 := by
    rw [rowMoment, trace_sum]
    refine le_trans (sum_le_sum fun a _ => ?_) (hmass i)
    rw [trace_smul, smul_eq_mul, trace_vecMulVec]
    rcases (hw i a).eq_or_lt with h | h
    · rw [← h, zero_mul]
    have he := real_inner_self_eq_norm_sq (toLp 2 (v i a))
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at he
    rw [he]
    exact mul_le_of_le_one_right h.le (pow_le_one₀ (norm_nonneg _) (hv i a h))
  obtain ⟨i, hi, a, ha, hg⟩ := exists_unused_forced_row hd w v hw hmass hsum htr htotal
    E hE hL (subspaceProjector_isStarProjection W) hl havg S hroom
  let x := toLp 2 (v i a)
  let t := √(L.trace / d) / 32
  let G := univ.filter fun k =>
    t ≤ ‖toLp 2 (forcedProjector (E k) L (subspaceProjector W) *ᵥ v i a)‖
  change d < 1024 * G.card at hg
  have hpos : 0 < t := by unfold t; positivity
  have hgeom (k) := forcedProjector_residual (hE k) L W (v i a) (hv i a ha)
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < G.card by omega)
  have hr : t ≤ ‖Wᗮ.starProjection x‖ := (mem_filter.mp hk).2.trans (hgeom k).1
  have hr' := norm_pos_iff.mp (hpos.trans_le hr)
  have hx : x ∉ W := by
    intro hx
    exact hr' ((Wᗮ.starProjection_apply_eq_zero_iff).mpr (W.le_orthogonal_orthogonal hx))
  refine ⟨i, hi, a, ha, hr, NormedSpace.norm_normalize hr',
    Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem x), Submodule.finrank_sup_span_singleton hx,
    G, hg, ?_⟩
  intro l hl' y hy
  exact (mem_filter.mp hl').2.trans ((hgeom l).2 y hy)

end PachSelection

end
