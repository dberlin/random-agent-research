module

public import VertexTransport

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

variable {V : Type} {E : Finset (Finset V)} {N t : ℕ}

/-- Both endpoints receive the same copy index. -/
def fourCopies (E : Finset (Finset V)) : Finset (Finset (Fin 4 × V)) :=
  ((univ : Finset (Fin 4)) ×ˢ E).image fun p => p.2.image (Prod.mk p.1)

theorem fourCopies_simple (simple : Graph E) : Graph (fourCopies E) := by
  intro f hf
  obtain ⟨⟨i,e⟩,he,rfl⟩ := mem_image.mp hf
  exact (card_image_of_injective e (Prod.mk_right_injective i)).trans
    (simple e (mem_product.mp he).2)

theorem fourCopies_card (simple : Graph E) : (fourCopies E).card = 4 * E.card := by
  unfold fourCopies
  rw [card_image_iff.mpr, card_product, card_univ, Fintype.card_fin]
  rintro ⟨i,e⟩ he ⟨j,f⟩ _ eq
  change e.image (Prod.mk i) = f.image (Prod.mk j) at eq
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by
    rw [simple e (mem_product.mp he).2]; decide)
  have h : (i,v) ∈ f.image (Prod.mk j) := eq ▸ mem_image_of_mem (Prod.mk i) hv
  obtain ⟨_,_,hp⟩ := mem_image.mp h
  have hij : i = j := congrArg Prod.fst hp.symm
  refine Prod.ext hij ?_
  simpa [image_image, Function.comp_def] using congrArg (image Prod.snd) eq

/-- Project each slice of a cover separately; isolated vertices cause no problem. -/
theorem fourCopies_price (price : ∀ k, (∃ C, Cover E C ∧ C.card ≤ k) ↔ t ≤ k) (k : ℕ) :
    (∃ C, Cover (fourCopies E) C ∧ C.card ≤ k) ↔ 4 * t ≤ k := by
  constructor
  · rintro ⟨C,hC,hk⟩
    calc
      4 * t = ∑ _ : Fin 4, t := by simp
      _ ≤ ∑ i : Fin 4, #{p ∈ C | p.1 = i} := by
        apply sum_le_sum
        intro i _
        apply (price _).mp
        refine ⟨(C.filter (fun p => p.1 = i)).image Prod.snd, ?_, card_image_le⟩
        intro e he
        have hi : e.image (Prod.mk i) ∈ fourCopies E :=
          mem_image.mpr ⟨(i,e), mem_product.mpr ⟨mem_univ _,he⟩, rfl⟩
        obtain ⟨p,hp,hc⟩ := hC _ hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
        exact ⟨v,hv,mem_image.mpr ⟨(i,v),mem_filter.mpr ⟨hc,rfl⟩,rfl⟩⟩
      _ = C.card := (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
      _ ≤ k := hk
  · intro hk
    obtain ⟨C,hC,ht⟩ := (price t).mpr le_rfl
    refine ⟨(univ : Finset (Fin 4)) ×ˢ C, ?_, ?_⟩
    · intro f hf
      obtain ⟨⟨i,e⟩,he,rfl⟩ := mem_image.mp hf
      obtain ⟨v,hv,hc⟩ := hC e (mem_product.mp he).2
      exact ⟨(i,v),mem_image_of_mem (Prod.mk i) hv,mem_product.mpr ⟨mem_univ _,hc⟩⟩
    · rw [card_product, card_univ, Fintype.card_fin]
      exact (Nat.mul_le_mul_left 4 ht).trans hk

theorem fourCopies_columns (σ : (Fin 4 × V) ≃ Fin N) (simple : Graph E) :
    (targets (code N) (aux N) (relabel σ (fourCopies E))).card =
      (aux N).card + 4 * E.card := by
  rw [count_targets (code_separates N) (relabel_simple σ (fourCopies_simple simple)),
    relabel_card, fourCopies_card simple]

theorem coverExists (simple : Graph E) : ∃ k, ∃ C, Cover E C ∧ C.card ≤ k := by
  refine ⟨_, E.biUnion id, ?_, le_rfl⟩
  intro e he
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [simple e he]; decide)
  exact ⟨v,hv,mem_biUnion.mpr ⟨e,he,hv⟩⟩

def coverPrice (E : Finset (Finset V)) (simple : Graph E) : ℕ :=
  Nat.find (coverExists simple)

theorem coverPrice_spec (simple : Graph E) (k : ℕ) :
    (∃ C, Cover E C ∧ C.card ≤ k) ↔ coverPrice E simple ≤ k := by
  constructor
  · exact fun h => Nat.find_min' (coverExists simple) h
  · intro h
    obtain ⟨C,hc,hl⟩ := Nat.find_spec (coverExists simple)
    exact ⟨C,hc,hl.trans h⟩

/-- The joint identity of Theorem 6 at every budget, for any numbering. -/
theorem fourCopies_joint (hN : 2 ≤ N) (σ : (Fin 4 × V) ≃ Fin N) (simple : Graph E) (s : ℕ) :
    Fits (targets (code N) (aux N) (relabel σ (fourCopies E))) s ↔
      (aux N).card + 4 * E.card + 4 * coverPrice E simple ≤ s := by
  rw [relabel_joint hN σ (fourCopies_simple simple) (fourCopies_price (coverPrice_spec simple)),
    fourCopies_card simple]

/-- At the paper's threshold of the number of columns plus `4*k`, the original
cover test is recovered, including at `k = 0`. -/
theorem fourCopies_budget (hN : 2 ≤ N) (σ : (Fin 4 × V) ≃ Fin N) (simple : Graph E) (k : ℕ) :
    let T := targets (code N) (aux N) (relabel σ (fourCopies E))
    Fits T (T.card + 4 * k) ↔ ∃ C, Cover E C ∧ C.card ≤ k := by
  dsimp only
  rw [fourCopies_joint hN σ simple, fourCopies_columns σ simple, coverPrice_spec simple]
  omega

#check fourCopies_joint
#check fourCopies_budget
#print axioms fourCopies_simple
#print axioms fourCopies_card
#print axioms fourCopies_price
#print axioms fourCopies_columns
#print axioms fourCopies_joint
#print axioms fourCopies_budget
end Multi.OrderReversal
