module

public import RankThin
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
namespace PartitionRank.Thin
open Classical Finset MvPolynomial

variable {I X F : Type*} [Field F] [Fintype X]

/-- A retraction onto a common kernel, differing from the identity only
on at most one pivot coordinate per independent constraint. -/
theorem eliminate (s : Finset I) (A : I → (X → F) →ₗ[F] F) (S : Set X) :
    ∃ (P : Finset X) (L : (X → F) →ₗ[F] (X → F)),
      (↑P : Set X) ⊆ S ∧ P.card ≤ s.card ∧
      (∀ x i, i ∉ P → L x i = x i) ∧
      (∀ x, (∀ i, i ∉ S → x i = 0) → ∀ j ∈ s, A j (L x) = 0) ∧
      ∀ x, (∀ j ∈ s, A j x = 0) → L x = x := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨∅,LinearMap.id,by simp,le_rfl,fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | insert j s hj ih =>
    by_cases h : ∃ i ∈ S, A j (Pi.single i 1) ≠ 0
    · obtain ⟨i,hi,ne⟩ := h
      let e : X → F := Pi.single i 1
      let b := (A j e)⁻¹ • e
      have hb : A j b = 1 := by
        have he : A j e ≠ 0 := ne
        simp [b,he]
      let Q : (X → F) →ₗ[F] X → F := LinearMap.id - (A j).smulRight b
      have eq (x : X → F) : Q x = x - (A j x) • b := rfl
      have off (x : X → F) (l : X) (hl : l ≠ i) : Q x l = x l := by
        simp [eq,b,e,hl]
      obtain ⟨P,L,hP,card,fixed,solves,onker⟩ := ih (fun t => (A t).comp Q)
      refine ⟨insert i P,Q.comp L,?_,?_,?_,?_,?_⟩
      · simpa using Set.insert_subset hi hP
      · rw [card_insert_of_notMem hj]
        exact (card_insert_le i P).trans (Nat.succ_le_succ card)
      · intro x l hl
        obtain ⟨ne,h⟩ := not_or.mp (mt mem_insert.mpr hl)
        exact (off _ l ne).trans (fixed x l h)
      · intro x hx t ht
        rcases mem_insert.mp ht with rfl | ht
        · simp [LinearMap.comp_apply,eq,hb]
        · exact solves x hx t ht
      · intro x hx
        have q : Q x = x := by simp [eq,hx j (mem_insert_self _ _)]
        have le := onker x (fun t ht => by
          rw [LinearMap.comp_apply,q,hx t (mem_insert_of_mem ht)])
        rw [LinearMap.comp_apply,le,q]
    · push Not at h
      obtain ⟨P,L,hP,card,fixed,solves,onker⟩ := ih A
      refine ⟨P,L,hP,card.trans (card_le_card (subset_insert _ _)),fixed,?_,
        fun x hx => onker x fun t ht => hx t (mem_insert_of_mem ht)⟩
      intro x hx t ht
      rcases mem_insert.mp ht with rfl | ht
      · have e : L x = ∑ i, (L x i) • (Pi.single i 1 : X → F) := by
          ext i; simp [Pi.single_apply]
        rw [e,map_sum]
        apply sum_eq_zero
        intro i _
        by_cases hi : i ∈ S
        · simp [h i hi]
        · rw [fixed x i (fun hp => hi (hP hp)),hx i hi,zero_smul,map_zero]
      · exact solves x hx t ht

/-- Explicit linear substitution for the free coordinates. -/
def linear (L : (X → F) →ₗ[F] X → F) (i : X) : MvPolynomial X F :=
  ∑ j, C (L (Pi.single j 1) i) * MvPolynomial.X j

theorem eval_linear (L : (X → F) →ₗ[F] X → F) (x : X → F) (i : X) :
    eval x (linear L i) = L x i := by
  have e : (∑ j, x j • (Pi.single j 1 : X → F)) = x := by
    ext t; simp [Pi.single_apply]
  calc
    _ = L (∑ j, x j • (Pi.single j 1 : X → F)) i := by
      simp [linear,map_sum,mul_comm]
    _ = _ := by rw [e]

theorem degree_linear (L : (X → F) →ₗ[F] X → F) (i : X) :
    (linear L i).totalDegree ≤ 1 := by
  unfold linear
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

/-- Sparsification over the ground field with the pivot equations and one
nonvanishing polynomial witness preserved simultaneously. -/
theorem kernel_point (s : Finset I) (A : I → (X → F) →ₗ[F] F) (S : Set X)
    (x : X → F) (hx : ∀ i, i ∉ S → x i = 0) (ha : ∀ j ∈ s, A j x = 0)
    (w : (X → F) → F) (hw : w x ≠ 0) (d : ℕ)
    (symbolic : ∀ L : (X → F) →ₗ[F] X → F, ∃ p : MvPolynomial X F,
      p.totalDegree ≤ d ∧ ∀ y, eval y p = w (L y)) :
    ∃ (y : X → F) (P : Finset X),
      P.card ≤ s.card + d ∧ (∀ i, i ∉ P → y i = 0) ∧
      (∀ i, i ∉ S → y i = 0) ∧ (∀ j ∈ s, A j y = 0) ∧ w y ≠ 0 := by
  obtain ⟨P,L,hP,card,fixed,solves,onker⟩ := eliminate s A S
  obtain ⟨p,hd,he⟩ := symbolic L
  obtain ⟨t,ht,ne⟩ := thin x p (by rwa [he,onker x ha])
  have hx' (i : X) (hi : i ∉ S) : mask x t i = 0 := by simp [mask,hx i hi]
  refine ⟨L (mask x t),P ∪ t,(card_union_le _ _).trans (Nat.add_le_add card (ht.trans hd)),
    ?_,?_,solves _ hx',by rwa [← he]⟩
  · intro i hi
    obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr hi)
    rw [fixed _ _ a,mask,ite_eq_right b]
  · intro i hi
    rw [fixed _ i (fun h => hi (hP h)),hx' i hi]

end PartitionRank.Thin
end
