module
public import FitCore

/-!
# Compressing the observations in a fitting search

Extract disjoint row bases in scan order. The scan tests rational Gram
matrices; it needs neither the responses nor a proposed fit. The pool is a
set of indices, so equal observations at different indices remain distinct.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
open Finset Matrix Submodule

variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]

/-- Determinant of the Gram matrix of the indicated predictor rows. -/
def predictorGram (M : Matrix ι τ ℚ) (S : Finset ι) : ℚ :=
  let B := M.submatrix (fun i : S => i.val) id
  (B * Bᵀ).det

theorem predictorGram_ne_zero (M : Matrix ι τ ℚ) (S : Finset ι) :
    predictorGram M S ≠ 0 ↔ LinearIndepOn ℚ M.row (S : Set ι) := by
  let B := M.submatrix (fun i : S => i.val) id
  change (B * Bᵀ).det ≠ 0 ↔ LinearIndependent ℚ B.row
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card, rank_self_mul_transpose,
    linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_row, eq_comm]
  rfl

/-- Scan from the right, accepting a row exactly when the enlarged family
is independent. Repetitions of the same index do not enlarge the family. -/
def predictorBasis (M : Matrix ι τ ℚ) : List ι → Finset ι
  | [] => ∅
  | i :: is =>
    let S := predictorBasis M is
    if predictorGram M (insert i S) ≠ 0 then insert i S else S

/-- Each scan selects an independent subset spanning every listed row. -/
theorem predictorBasis_spec (M : Matrix ι τ ℚ) (is : List ι) :
    let S := predictorBasis M is
    (∀ i ∈ S, i ∈ is) ∧ LinearIndepOn ℚ M.row (S : Set ι) ∧
      ∀ i ∈ is, M.row i ∈ span ℚ (M.row '' (S : Set ι)) := by
  induction is with
  | nil => simp [predictorBasis, linearIndepOn_empty]
  | cons i is ih =>
    obtain ⟨hsub, hind, hspan⟩ := ih
    rw [predictorBasis]
    split
    · next h =>
      refine ⟨fun j hj => List.mem_cons.mpr ((mem_insert.mp hj).imp_right (hsub j)),
        (predictorGram_ne_zero M _).mp h, ?_⟩
      rw [coe_insert]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact subset_span (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      · exact span_mono (Set.image_mono (Set.subset_insert _ _)) (hspan j hj)
    · next h =>
      refine ⟨fun j hj => List.mem_cons_of_mem _ (hsub j hj), hind, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · by_contra hn
        apply h
        rw [predictorGram_ne_zero, coe_insert]
        exact hind.insert hn
      · exact hspan j hj

/-- Remove the selected indices before the next round. Stop early exactly
when the remaining rows have zero span. -/
def extractPredictors (M : Matrix ι τ ℚ) : ℕ → List ι → Finset ι
  | 0, _ => ∅
  | n + 1, is =>
    let S := predictorBasis M is
    if S = ∅ then ∅ else S ∪ extractPredictors M n (is.filter fun i => i ∉ S)

open scoped Classical

/-- For any rational subspace, an omitted row outside it certifies at least
one distinct retained row outside it per round. This applies in particular
to the rational rows annihilated by an arbitrary real normal. -/
theorem extractPredictors_spec (M : Matrix ι τ ℚ) (n : ℕ) (is : List ι) :
    let P := extractPredictors M n is
    (∀ i ∈ P, i ∈ is) ∧ P.card ≤ Fintype.card τ * n ∧
      ∀ H : Submodule ℚ (τ → ℚ), ∀ i ∈ is, i ∉ P → M.row i ∉ H →
        n ≤ (P.filter fun j => M.row j ∉ H).card := by
  induction n generalizing is with
  | zero => simp [extractPredictors]
  | succ n ih =>
    let S := predictorBasis M is
    obtain ⟨hsub, hind, hspan⟩ := predictorBasis_spec M is
    have hit (H : Submodule ℚ (τ → ℚ)) (i : ι) (hi : i ∈ is) (ho : M.row i ∉ H) :
        ∃ j ∈ S, M.row j ∉ H := by
      by_contra! h
      apply ho
      apply (show span ℚ (M.row '' (S : Set ι)) ≤ H from span_le.mpr ?_) (hspan i hi)
      rintro _ ⟨j, hj, rfl⟩
      exact h j hj
    rw [extractPredictors]
    split
    · next h =>
      refine ⟨by simp, by simp, ?_⟩
      intro H i hi _ ho
      obtain ⟨j, hj, _⟩ := hit H i hi ho
      exact absurd hj (by simp [S, h])
    · let rest := is.filter fun i => i ∉ S
      let P := extractPredictors M n rest
      obtain ⟨hp, hsize, hout⟩ := ih rest
      have hdis : Disjoint S P := disjoint_left.mpr fun j hj hj' =>
        (of_decide_eq_true (List.mem_filter.mp (hp j hj')).2) hj
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases mem_union.mp hj with hj | hj
        · exact hsub j hj
        · exact (List.mem_filter.mp (hp j hj)).1
      · have hs : S.card ≤ Fintype.card τ := by
          have h := (show LinearIndependent ℚ (fun i : S => M.row i.val) from hind).fintype_card_le_finrank
          simpa only [Fintype.card_coe, Module.finrank_pi] using h
        rw [Nat.mul_succ, add_comm]
        exact (card_union_le _ _).trans (Nat.add_le_add hs hsize)
      · intro H i hi hn ho
        obtain ⟨hs, hp'⟩ := not_or.mp (mt mem_union.mpr hn)
        have htail := hout H i (List.mem_filter.mpr ⟨hi, decide_eq_true hs⟩) hp' ho
        have hpos : 0 < (S.filter fun j => M.row j ∉ H).card := by
          obtain ⟨j, hj, hjo⟩ := hit H i hi ho
          exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hjo⟩⟩
        rw [filter_union, card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _)),
          add_comm]
        exact Nat.add_le_add hpos htail

/-- The only fitting parameter used to compress the pool is the error budget. -/
def retainedPool (M : Matrix ι τ ℚ) (u : ℕ) (is : List ι) : Finset ι :=
  extractPredictors M (2 * u + 1) is

/-- A real hyperplane cuts out a rational subspace of the predictor space. -/
private noncomputable def realNormal (z : τ → ℝ) : (τ → ℚ) →ₗ[ℚ] ℝ where
  toFun v := ∑ k, (v k : ℝ) * z k
  map_add' v w := by simp [add_mul, sum_add_distrib]
  map_smul' a v := by simp [Rat.smul_def, mul_assoc, mul_sum]

variable [Fintype ι] {M : Matrix ι τ ℚ} {f : ι → ℚ} {u : ℕ} {x : τ → ℚ}

/-- If every outside row was retained, use the original guarantee. Otherwise
there are at least `2u+1` outside rows in the pool, at most `u` of them bad. -/
theorem retainedPool_outside (hp : Pass M f u x) (hg : GoodOutside M f u x)
    (is : List ι) (hall : ∀ i, i ∈ is) (z : τ → ℝ) (hz : z ≠ 0) :
    u < ((retainedPool M u is).filter fun i =>
      (M *ᵥ x) i = f i ∧ (∑ k, (M i k : ℝ) * z k) ≠ 0).card := by
  let P := retainedPool M u is
  let H := LinearMap.ker (realNormal z)
  let G (i : ι) := (M *ᵥ x) i = f i ∧ M.row i ∉ H
  change u < (P.filter G).card
  by_cases h : ∀ i, M.row i ∉ H → i ∈ P
  · refine lt_of_lt_of_le (hg z hz) (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨h i (mem_filter.mp hi).2.2, (mem_filter.mp hi).2⟩
  push Not at h
  obtain ⟨i, ho, hn⟩ := h
  have hmany := (extractPredictors_spec M (2 * u + 1) is).2.2 H i (hall i) hn ho
  let D := univ.filter fun j => (M *ᵥ x - f) j ≠ 0
  have hsub : (P.filter fun j => M.row j ∉ H) ⊆ P.filter G ∪ D := by
    intro j hj
    obtain ⟨hj, hjo⟩ := mem_filter.mp hj
    by_cases he : (M *ᵥ x) j = f j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj, he, hjo⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr he⟩)
  have bound : 2 * u + 1 ≤ (P.filter G).card + u :=
    hmany.trans ((card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hp _)))
  omega

omit [DecidableEq ι] [Fintype ι] in
private theorem card_on_pool (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (univ.filter fun i : S => p i.val).card = (S.filter p).card := by
  rw [← attach_eq_univ, filter_attach, card_map, card_attach]

/-- The compressed instance uses the original observations at retained
indices. It still admits the same passing fit with the same outside count. -/
theorem retainedPool_spec (hp : Pass M f u x) (hg : GoodOutside M f u x)
    (is : List ι) (hall : ∀ i, i ∈ is) :
    let P := retainedPool M u is
    let A := M.submatrix (fun i : P => i.val) id
    let b := fun i : P => f i.val
    P.card ≤ Fintype.card τ * (2 * u + 1) ∧ Pass A b u x ∧ GoodOutside A b u x := by
  let P := retainedPool M u is
  refine ⟨(extractPredictors_spec M (2 * u + 1) is).2.1, ?_, ?_⟩
  · refine le_trans (card_on_pool P (fun i => (M *ᵥ x - f) i ≠ 0)).le ?_
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) hp
  · intro z hz
    exact lt_of_lt_of_eq (retainedPool_outside hp hg is hall z hz)
      (card_on_pool P (fun i => (M *ᵥ x) i = f i ∧ (∑ k, (M i k : ℝ) * z k) ≠ 0)).symm

end ThresholdCounting.ImplicitRecovery
