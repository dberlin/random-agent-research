module

public import PachChen
public import PachForcing
public import PachRetained

/-! # Lifting a simultaneous comparison through the forced rows -/

@[expose] public section
namespace PachSelection

open Matrix Module Finset Metric Real MeasureTheory WithLp
open scoped InnerProductSpace Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Eliminate the component in the fixed span from each new row. Only
    left elimination is needed: the lower left block can remain nonzero. -/
theorem det_gram_projected (x : ι → V) (g : κ → V) :
    let W := Submodule.span ℝ (Set.range g)
    (Matrix.gram ℝ (Sum.elim x g)).det =
      (Matrix.gram ℝ (fun i => Wᗮ.orthogonalProjectionOnto (x i))).det * (Matrix.gram ℝ g).det := by
  intro W
  let z := fun i => Wᗮ.starProjection (x i)
  let v := Sum.elim x g
  let H := Matrix.gram ℝ v
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (W.starProjection_apply_mem (x i))
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (Matrix.of fun i j => -c i j) 0 1
  have hT : T.det = 1 := by simp [T]
  have hz (i) := (Submodule.mem_orthogonal' W (z i)).mp (Wᗮ.starProjection_apply_mem (x i))
  have hrow (i : ι) (j : ι ⊕ κ) : (T * H) (Sum.inl i) j = inner ℝ (z i) (v j) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [T, H, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
      gram_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    unfold z
    rw [Submodule.starProjection_orthogonal_val, inner_sub_left, ← hc, sum_inner]
    simp only [v, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left]
  have hbot (i : κ) (j : ι ⊕ κ) : (T * H) (Sum.inr i) j = H (Sum.inr i) j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, T, Matrix.one_apply]
  have hblock : T * H = fromBlocks (Matrix.gram ℝ z) 0 H.toBlocks₂₁ (Matrix.gram ℝ g) := by
    ext i j
    cases i with
    | inl i =>
      rw [hrow]
      cases j with
      | inl j =>
        change inner ℝ (z i) (x j) = inner ℝ (z i) (z j)
        conv_rhs => rhs; unfold z; rw [Submodule.starProjection_orthogonal_val]
        rw [inner_sub_right, hz i _ (W.starProjection_apply_mem (x j)), sub_zero]
      | inr j => exact hz i (g j) (Submodule.subset_span ⟨j, rfl⟩)
    | inr i => rw [hbot]; cases j <;> rfl
  have hdet := congrArg Matrix.det hblock
  rw [det_mul, hT, one_mul, det_fromBlocks_zero₁₂] at hdet
  exact hdet

variable {d : ℕ}

/-- A gain in the projected log volume is realized by a full transversal in
    the enlarged bodies, with the fixed colors kept exactly as selected. -/
theorem exists_lifted_matrix (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hf : ∀ i, Convex ℝ (K i)) (hz : ∀ i, 0 ∈ K i)
    (S : Finset (Fin d)) (y : Fin d → EuclideanSpace ℝ (Fin d))
    (hs : S.card < d) (hy : ∀ i ∈ S, y i ∈ K i) (hdim : finrank ℝ (sp y S) = S.card)
    (hg : 0 < (gramOn y S).det) {x F g : ℝ}
    (hl : F + g ≤ log (√(gramOn y S).det) + projectedLog K x S (sp y S)) :
    ∃ X : Matrix (Fin d) (Fin d) ℝ, (∀ i, toLp 2 (X i) ∈ K i + closedBall 0 (exp (-x))) ∧
      exp (F + g) ≤ |X.det| := by
  let W := sp y S
  let J := univ \ S
  let D := fun i => K i + closedBall 0 (exp (-x))
  let L := fun i : J => Wᗮ.orthogonalProjectionOnto '' D i
  have hn : finrank ℝ Wᗮ = d - S.card := by
    have hh := W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
    rw [show finrank ℝ W = _ from hdim] at hh
    omega
  have hcard : Fintype.card J = finrank ℝ Wᗮ := by
    rw [hn, Fintype.card_coe, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  have hk (i : J) : IsCompact (L i) :=
    ((hc i).add (isCompact_closedBall _ _)).image Wᗮ.orthogonalProjectionOnto.continuous
  have hcv (i : J) : Convex ℝ (L i) :=
    ((hf i).add (convex_closedBall _ _)).linear_image Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hz' (i : J) : (0 : Wᗮ) ∈ interior (L i) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (closedBall_mem_nhds _ (exp_pos (-x))) ?_
    intro z h
    exact ⟨z, ⟨0, hz i, z, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp h), zero_add _⟩,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  obtain ⟨z, hw, hdet⟩ := exists_steiner_gram L (hn.symm ▸ Nat.sub_pos_of_lt hs) hcard hk hcv hz'
  choose u hu hu' using hw
  let r := fun i => if hi : i ∈ J then u ⟨i, hi⟩ else y i
  let X : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i => (r i).ofLp
  have hr (i : J) : r i = u i := dite_eq_left i.property
  have hs' (i : S) : r i = y i := dite_eq_right (by simp [J, i.property])
  refine ⟨X, fun i => ?_, ?_⟩
  · change r i ∈ D i
    by_cases hi : i ∈ J
    · rw [hr ⟨i, hi⟩]; exact hu ⟨i, hi⟩
    · have h : i ∈ S := by simpa [J] using hi
      rw [hs' ⟨i, h⟩]
      exact ⟨_, hy i h, 0, mem_closedBall_self (exp_pos _).le, add_zero _⟩
  have hfactor : X.det ^ 2 = (Matrix.gram ℝ z).det * (gramOn y S).det := by
    rw [← rowGram_univ_det, rowGram_eq_gramOn, ← sdiff_union_of_subset (subset_univ S)]
    let e := Equiv.Finset.union J S sdiff_disjoint
    rw [← det_submatrix_equiv_self e]
    have he : (gramOn (fun i => toLp 2 (X i)) (J ∪ S)).submatrix e e =
        Matrix.gram ℝ (Sum.elim u (fun i : S => y i)) := by
      have hv (a : J ⊕ S) : toLp 2 (X (e a).val) = Sum.elim u (fun i : S => y i) a := by
        cases a with
        | inl i => exact hr i
        | inr i => exact hs' i
      ext a b
      simp only [gramOn, submatrix_apply, gram_apply, hv]
    rw [he, det_gram_projected]
    change (Matrix.gram ℝ (fun i => Wᗮ.orthogonalProjectionOnto (u i))).det * _ = _
    rw [funext hu']
    rfl
  have hv : exp (projectedLog K x S W) ^ 2 ≤ (Matrix.gram ℝ z).det := by
    unfold L D at hdet
    rw [hn, Nat.cast_sub hs.le] at hdet
    unfold projectedLog
    rw [← Finset.sum_coe_sort J]
    exact hdet
  have h := pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hl) 2
  rw [exp_add (log _), exp_log (sqrt_pos.mpr hg), mul_pow, sq_sqrt hg.le, mul_comm] at h
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, hfactor]
  exact h.trans (mul_le_mul_of_nonneg_right hv hg.le)

end PachSelection
