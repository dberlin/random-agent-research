module
public import ImplicitRecovery

@[expose] public section
namespace ThresholdCounting.Recover
open Finset Matrix Module Submodule ImplicitRecovery

variable {s v r d γ : ℕ}

/-- Deleting fewer columns than the row distance preserves the column space:
the transpose has precisely the same kernel after restriction. -/
private theorem clean_columns (A : Matrix (Fin s) (Fin v) ℚ) (hr : A.rank = r)
    (bad : Finset (Fin v)) (hb : bad.card ≤ d)
    (hd : DistanceAbove (span ℚ (Set.range A.row)) d) :
    ∃ J : Fin r → Fin v, (∀ k, J k ∉ bad) ∧
      span ℚ (Set.range (A.submatrix id J).col) = span ℚ (Set.range A.col) := by
  classical
  let G := {j // j ∉ bad}
  let B := A.submatrix id (Subtype.val : G → Fin v)
  have hk : Bᵀ.mulVecLin.ker = Aᵀ.mulVecLin.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    constructor
    · intro hx
      by_contra hn
      have hm : Aᵀ *ᵥ x ∈ span ℚ (Set.range A.row) := by
        rw [← col_transpose, ← range_mulVecLin]
        exact Aᵀ.mulVecLin.mem_range_self x
      apply (hd _ hm hn).not_ge
      refine le_trans (card_le_card ?_) hb
      intro j hj
      by_contra hj'
      exact (mem_filter.mp hj).2 (congrFun hx (⟨j, hj'⟩ : G))
    · intro hx
      funext j
      exact congrFun hx j.val
  have hB : B.rank = r := by
    rw [← rank_transpose B, ← hr, ← rank_transpose A]
    have h₁ := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [hk] at h₁
    exact Nat.add_right_cancel (h₁.trans Aᵀ.mulVecLin.finrank_range_add_finrank_ker.symm)
  have hs : span ℚ (Set.range B.col) = span ℚ (Set.range A.col) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.val, rfl⟩
    · rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols, hB, hr]
  obtain ⟨K, a, ha, hspan, hind⟩ := exists_linearIndependent' ℚ B.col
  let := Fintype.ofInjective a ha
  have hcard : Fintype.card K = r := by
    rw [← finrank_span_eq_card hind, hspan, ← rank_eq_finrank_span_cols, hB]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k => (a (e k)).val, fun k => (a (e k)).property, ?_⟩
  rw [← hs, ← hspan]
  congr 1
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e k, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨l, rfl⟩ := e.surjective k
    exact ⟨l, rfl⟩

/-- Each true entry has a certificate using just one invertible observed minor,
its observed right-hand side and the observed entries in the target row.
The empty minor covers rank zero. -/
theorem clean_minor {W L E : Matrix (Fin s) (Fin v) ℚ}
    (hw : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) d)
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (γ * (r + 1)))
    (i : Fin s) (j : Fin v) :
    ∃ (I : Fin r → Fin s) (J : Fin r → Fin v) (x : Fin r → ℚ),
      (W.submatrix I J).det ≠ 0 ∧
      (W.submatrix I J) *ᵥ x = (fun k => W (I k) j) ∧
      L i j = ∑ k, W i (J k) * x k := by
  classical
  obtain ⟨J, hJ, hs⟩ := clean_columns L hr (univ.filter fun k => E i k ≠ 0) (her i) hrow
  let A := L.submatrix id J
  have ha : Aᵀ.rank = r := by
    rw [rank_transpose, rank_eq_finrank_span_cols, hs, ← rank_eq_finrank_span_cols, hr]
  have hd : DistanceAbove (span ℚ (Set.range Aᵀ.row)) (γ * (r + 1)) := by
    change DistanceAbove (span ℚ (Set.range A.col)) _
    rw [hs]
    exact hcol
  let S := insert j (univ.image J)
  let F (k : Fin v) := univ.filter fun l => E l k ≠ 0
  have hb : (S.biUnion F).card ≤ γ * (r + 1) := by
    have hc : S.card ≤ r + 1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
    refine card_biUnion_le.trans ((sum_le_card_nsmul S (fun k => (F k).card) γ
      (fun k _ => hec k)).trans ?_)
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hc
  obtain ⟨I, hI, ht⟩ := clean_columns Aᵀ ha _ hb hd
  have clean (l : Fin r) (k : Fin v) (hk : k ∈ S) : W (I l) k = L (I l) k := by
    have hz : E (I l) k = 0 := by
      by_contra hn
      exact hI l (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
    rw [hw, Matrix.add_apply, hz, add_zero]
  have hj (k : Fin r) : J k ∈ S := mem_insert_of_mem (mem_image_of_mem J (mem_univ k))
  have hm : W.submatrix I J = L.submatrix I J := by
    ext l k
    exact clean l _ (hj k)
  have hmem : L.col j ∈ span ℚ (Set.range A.col) := by
    rw [hs]
    exact subset_span (Set.mem_range_self j)
  rw [← range_mulVecLin] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨I, J, x, ?_, ?_, ?_⟩
  · rw [hm, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
      ← rank_transpose]
    change (Aᵀ.submatrix id I).rank = _
    rw [rank_eq_finrank_span_cols, ht, ← rank_eq_finrank_span_cols, ha, Fintype.card_fin]
  · rw [hm]
    funext l
    rw [clean l j (mem_insert_self _ _)]
    exact congrFun hx (I l)
  · have hi (k : Fin r) : W i (J k) = L i (J k) := by
      have hz : E i (J k) = 0 := by
        by_contra hn
        exact hJ k (mem_filter.mpr ⟨mem_univ _, hn⟩)
      rw [hw, Matrix.add_apply, hz, add_zero]
    simp only [hi]
    exact (congrFun hx i).symm

#print axioms clean_minor
end ThresholdCounting.Recover
