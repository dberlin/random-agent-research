module
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Uniqueness of a low-rank plus sparse decomposition

Only the true matrix needs distance bounds. Short relations of a competing
matrix transfer to the true kernel, and rank then forces the same row space.
The argument includes rank zero and either orientation of the distance bounds.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
noncomputable section
open Finset Matrix Module Submodule

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Minimum nonzero weight strictly above `t`, vacuous for the zero space. -/
def DistanceAbove (U : Submodule ℚ (ι → ℚ)) (t : ℕ) : Prop :=
  ∀ x ∈ U, x ≠ 0 → t < hammingNorm x

omit [Fintype ι] in
/-- Select a column basis. Modulo the short relations, each coordinate
vector is a combination of the corresponding basis coordinates. Counting
these coordinates by rank-nullity proves that the relations span the kernel. -/
theorem ker_eq_span_short (A : Matrix ι κ ℚ) :
    A.mulVecLin.ker = span ℚ {x | A *ᵥ x = 0 ∧ hammingNorm x ≤ A.rank + 1} := by
  classical
  obtain ⟨J, a, ha, hspan, hind⟩ := exists_linearIndependent' ℚ A.col
  let := Fintype.ofInjective a ha
  have hcard : Fintype.card J = A.rank := by
    rw [← finrank_span_eq_card hind, hspan, A.rank_eq_finrank_span_cols]
  let e := Pi.basisFun ℚ κ
  let S := span ℚ (Set.range (e ∘ a))
  let T := span ℚ {x | A *ᵥ x = 0 ∧ hammingNorm x ≤ A.rank + 1}
  have hmap : S.map A.mulVecLin = A.mulVecLin.range := by
    have he : A.mulVecLin ∘ (e ∘ a) = A.col ∘ a := by
      funext k
      simp [e]
    unfold S
    rw [map_span, ← Set.range_comp, he, hspan, range_mulVecLin]
  have htop : T ⊔ S = ⊤ := by
    rw [eq_top_iff, ← e.span_eq]
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj := A.mulVecLin.mem_range_self (e j)
    rw [← hmap] at hj
    obtain ⟨y, hy, heq⟩ := mem_map.mp hj
    refine mem_sup.mpr ⟨e j - y, subset_span ⟨?_, ?_⟩, y, hy, sub_add_cancel _ _⟩
    · change A.mulVecLin (e j - y) = 0
      rw [map_sub, heq, sub_self]
    · have hsub : univ.filter (fun k => (e j - y) k ≠ 0) ⊆ insert j (univ.image a) := by
        intro k hk
        by_contra hmiss
        have hkj : k ≠ j := fun h => hmiss (mem_insert.mpr (.inl h))
        have hka (l : J) : k ≠ a l := fun h =>
          hmiss (mem_insert.mpr (.inr (mem_image.mpr ⟨l, mem_univ _, h.symm⟩)))
        have hz : S ≤ LinearMap.ker (LinearMap.proj k : (κ → ℚ) →ₗ[ℚ] ℚ) := by
          apply span_le.mpr
          rintro _ ⟨l, rfl⟩
          exact LinearMap.mem_ker.mpr (by simp [e, Pi.single_eq_of_ne (hka l)])
        have hyk : y k = 0 := LinearMap.mem_ker.mp (hz hy)
        exact (mem_filter.mp hk).2 (by simp [e, Pi.single_eq_of_ne hkj, hyk])
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (card_univ.trans hcard).le) 1))
  have hS : finrank ℚ S = A.rank :=
    (finrank_span_eq_card (e.linearIndependent.comp a ha)).trans hcard
  have hdim := T.finrank_sup_add_finrank_inf_eq S
  rw [htop, finrank_top, hS] at hdim
  have hnull : A.rank + finrank ℚ A.mulVecLin.ker = finrank ℚ (κ → ℚ) :=
    A.mulVecLin.finrank_range_add_finrank_ker
  have hle : T ≤ A.mulVecLin.ker := span_le.mpr fun _ hx => LinearMap.mem_ker.mpr hx.1
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

private theorem weight_sub {x y : ι → ℚ} {k : ℕ}
    (hx : hammingNorm x ≤ k) (hy : hammingNorm y ≤ k) : hammingNorm (x - y) ≤ 2 * k := by
  have h := hammingDist_triangle y 0 x
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm,
    add_comm (-y), ← sub_eq_add_neg] at h
  rw [two_mul]
  exact h.trans (Nat.add_le_add hy hx)

/-- Only the columns indexed by nonzero coefficients can contribute. -/
theorem weight_mulVec {A : Matrix ι κ ℚ} {k : ℕ}
    (h : ∀ j, hammingNorm (A.col j) ≤ k) (x : κ → ℚ) :
    hammingNorm (A *ᵥ x) ≤ k * hammingNorm x := by
  classical
  let I := univ.filter fun j => x j ≠ 0
  let F (j : κ) := univ.filter fun i => A i j ≠ 0
  have hsub : univ.filter (fun i => (A *ᵥ x) i ≠ 0) ⊆ I.biUnion F := by
    intro i hi
    by_contra hmiss
    apply (mem_filter.mp hi).2
    refine sum_eq_zero fun j _ => ?_
    by_cases hx : x j = 0
    · exact mul_eq_zero_of_right _ hx
    have hij : A i j = 0 := by
      by_contra hn
      exact hmiss (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
    exact mul_eq_zero_of_left hij _
  rw [mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul I (fun j => (F j).card) k (fun j _ => h j)))

/-- A competing matrix cannot have a short dependence that fails for `L`:
its image under `L` would be a nonzero column-space word of too small weight. -/
theorem kernel_transfer {L B : Matrix ι κ ℚ} {k r : ℕ}
    (hr : B.rank ≤ r) (hs : ∀ j, hammingNorm ((L - B).col j) ≤ k)
    (hd : DistanceAbove (span ℚ (Set.range L.col)) (k * (r + 1))) :
    B.mulVecLin.ker ≤ L.mulVecLin.ker := by
  rw [ker_eq_span_short B]
  apply span_le.mpr
  rintro x ⟨hx, hw⟩
  apply LinearMap.mem_ker.mpr
  change L *ᵥ x = 0
  by_contra hn
  have hmem : L *ᵥ x ∈ span ℚ (Set.range L.col) := by
    rw [← range_mulVecLin]
    exact L.mulVecLin.mem_range_self x
  have hwt := weight_mulVec hs x
  rw [sub_mulVec, hx, sub_zero] at hwt
  exact (hd _ hmem hn).not_ge (hwt.trans (Nat.mul_le_mul_left k
    (hw.trans (Nat.add_le_add_right hr 1))))

/-- A row vanishing on the kernel of `L` factors through `L`. Express the
resulting functional in the coordinate basis to obtain an actual row combination. -/
private theorem row_mem_of_ker_le {L B : Matrix ι κ ℚ}
    (h : L.mulVecLin.ker ≤ B.mulVecLin.ker) (i : ι) :
    B.row i ∈ span ℚ (Set.range L.row) := by
  classical
  let f : Dual ℚ (κ → ℚ) := (LinearMap.proj i).comp B.mulVecLin
  have hf : f ∈ L.mulVecLin.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, mem_dualAnnihilator]
    intro x hx
    exact congrFun (LinearMap.mem_ker.mp (h hx)) i
  obtain ⟨φ, hφ⟩ := hf
  rw [← col_transpose, ← range_mulVecLin]
  refine ⟨fun k => φ (Pi.basisFun ℚ ι k), ?_⟩
  funext j
  have hev := LinearMap.congr_fun hφ (Pi.single j 1)
  simp only [LinearMap.dualMap_apply, f, LinearMap.comp_apply, LinearMap.proj_apply,
    mulVecLin_apply, mulVec_single_one] at hev
  have hsum := congrArg φ ((Pi.basisFun ℚ ι).sum_repr (L.col j))
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at hsum
  exact hsum.trans hev

variable {L B E F W : Matrix ι κ ℚ} {d γ r : ℕ}

/-- The primal orientation. No distance hypothesis is imposed on `B`. -/
theorem primal_uniqueness (heq : L + E = B + F) (hr : L.rank = r) (hb : B.rank ≤ r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hfr : ∀ i, hammingNorm (F.row i) ≤ d) (hfc : ∀ j, hammingNorm (F.col j) ≤ γ)
    (hrow : DistanceAbove (span ℚ (Set.range L.row)) (2 * d))
    (hcol : DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) :
    B = L ∧ F = E := by
  have hdiff : L - B = F - E := sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm B F))
  have hsmall (j : κ) : hammingNorm ((L - B).col j) ≤ 2 * γ := by
    rw [hdiff, col_sub, Pi.sub_apply]
    exact weight_sub (hfc j) (hec j)
  have hker := kernel_transfer hb hsmall hcol
  have hsame : B.mulVecLin.ker = L.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_le hker
    have hL := L.mulVecLin.finrank_range_add_finrank_ker
    have hB := B.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hr hb
    omega
  have hBL : B = L := by
    ext i j
    have hmem := (span ℚ (Set.range L.row)).sub_mem
      (subset_span (Set.mem_range_self i)) (row_mem_of_ker_le hsame.ge i)
    have hwt : hammingNorm (L.row i - B.row i) ≤ 2 * d := by
      change hammingNorm ((L - B).row i) ≤ 2 * d
      rw [hdiff, row_sub, Pi.sub_apply]
      exact weight_sub (hfr i) (her i)
    have hz : L.row i - B.row i = 0 := by
      by_contra hn
      exact (hrow _ hmem hn).not_ge hwt
    exact congrFun (sub_eq_zero.mp hz).symm j
  rw [hBL] at heq
  exact ⟨hBL, (add_left_cancel heq).symm⟩

/-- Global uniqueness for either orientation, including an alternative of
strictly smaller rank. All four sparse-error bounds count actual entries. -/
theorem global_uniqueness (hW : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1))))
    (hW' : W = B + F) (hb : B.rank ≤ r)
    (hfr : ∀ i, hammingNorm (F.row i) ≤ d) (hfc : ∀ j, hammingNorm (F.col j) ≤ γ) :
    B = L ∧ F = E := by
  have heq := hW.symm.trans hW'
  rcases hd with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
  · exact primal_uniqueness heq hr hb her hec hfr hfc hrow hcol
  · have ht := congrArg Matrix.transpose heq
    rw [transpose_add, transpose_add] at ht
    obtain ⟨hl, he⟩ := primal_uniqueness ht (L.rank_transpose.trans hr)
      (B.rank_transpose.le.trans hb) hec her hfc hfr hcol hrow
    exact ⟨transpose_injective hl, transpose_injective he⟩

end
end ThresholdCounting.ImplicitRecovery
