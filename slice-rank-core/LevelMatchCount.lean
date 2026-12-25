module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

abbrev Box (n : ℕ) := Finset (Fin n)
abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)
variable {n m : ℕ}

private def fibre (S T : Box n) := {p : Shuffle n | S.image p = T}.toFinset

private lemma compare (S T U : Box n) (h : #T = #U) :
    #(fibre S T) ≤ #(fibre S U) := by
  let e : T ≃ U := Fintype.equivOfCardEq (by simpa using h)
  let q := e.extendSubtype
  have hq : T.image q = U := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact e.extendSubtype_mem x hx
    · rw [card_image_of_injective _ q.injective, h]
  apply card_le_card_of_injOn (fun p : Shuffle n => p.trans q)
  · intro p hp
    have hS : S.image p = T := by simpa [fibre] using hp
    have : S.image (p.trans q) = U := by
      change S.image (q ∘ p) = U
      rw [← image_image, hS, hq]
    simpa [fibre] using this
  · intro a _ b _ he
    exact Equiv.ext fun x => q.injective (congrArg (fun p : Shuffle n => p x) he)

/-- Exact sampling without replacement, by uniform fibres of the image map. -/
theorem sample (S B : Box n) (hs : #S = m) :
    n.choose m * #{p : Shuffle n | S.image p ⊆ B} =
      (#B).choose m * Fintype.card (Shuffle n) := by
  have count (U : Box n) :
      #{p : Shuffle n | S.image p ⊆ U} = (#U).choose m * #(fibre S S) := by
    let f : Shuffle n → Box n := fun p => S.image p
    let P := univ.filter fun p : Shuffle n => S.image p ⊆ U
    have h (p) (hp : p ∈ P) : f p ∈ U.powersetCard m := by
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2, (card_image_of_injective _ p.injective).trans hs⟩
    change #P = _
    rw [card_eq_sum_card_fiberwise h]
    calc
      _ = ∑ _ ∈ U.powersetCard m, #(fibre S S) := by
        apply sum_congr rfl
        intro T ht
        obtain ⟨hTU,hT⟩ := mem_powersetCard.mp ht
        have eq : P.filter (fun p => f p = T) = fibre S T := by
          ext p
          simp only [P, f, mem_filter, mem_univ, true_and, fibre, Set.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨And.right, fun a => ⟨a ▸ hTU,a⟩⟩
        rw [eq]
        exact le_antisymm (compare S T S (hT.trans hs.symm)) (compare S S T (hs.trans hT.symm))
      _ = _ := by rw [sum_const, card_powersetCard]; rfl
  have h := count univ
  simp only [subset_univ, filter_true, card_univ, Fintype.card_fin] at h
  rw [count, h, mul_left_comm]

def blocked (A B : Box n) (m : ℕ) : Finset (Shuffle n) :=
  univ.filter fun p => m ≤ #(A.filter fun x => p x ∈ B)

theorem blocked_bound (A B : Box n) (m : ℕ) :
    n.choose m * #(blocked A B m) ≤
      (#A).choose m * (#B).choose m * Fintype.card (Shuffle n) := by
  let g (S : Box n) := univ.filter fun p : Shuffle n => S.image p ⊆ B
  have sub : blocked A B m ⊆ (A.powersetCard m).biUnion g := by
    intro p hp
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (mem_filter.mp hp).2
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _),hs⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hS hx)).2
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ A.powersetCard m, (#B).choose m * Fintype.card (Shuffle n) := by
      exact sum_congr rfl fun S hs => sample S B (mem_powersetCard.mp hs).2
    _ ≤ _ := by
      rw [sum_const, card_powersetCard, mul_assoc]
      exact le_rfl

#check sample
#print axioms sample
#check blocked_bound
#print axioms blocked_bound
end SliceCore.LevelMatch
