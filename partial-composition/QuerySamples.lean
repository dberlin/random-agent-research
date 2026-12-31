module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {A J : Type} [Fintype J] [Fintype A]

/-- Every assignment satisfying independent coordinate restrictions. -/
def box (S : Finset J) (p : J → Finset A) :=
  Fintype.piFinset fun j => if j ∈ S then p j else univ

lemma box_mem {S : Finset J} {p : J → Finset A} {f : J → A} :
    f ∈ box S p ↔ ∀ j ∈ S, f j ∈ p j := by
  rw [box,Fintype.mem_piFinset]
  constructor
  · intro h j hj
    simpa only [ite_eq_left hj] using h j
  · intro h j
    split
    · exact h _ (by assumption)
    · exact mem_univ _

lemma box_card (S : Finset J) (p : J → Finset A) :
    (box S p).card = (∏ j ∈ S, (p j).card) * Fintype.card A ^ (Fintype.card J-S.card) := by
  rw [box,Fintype.card_piFinset,← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [ite_eq_left hj]
  · calc
      _ = ∏ _j ∈ Sᶜ, Fintype.card A := prod_congr rfl fun j hj => by
        rw [ite_eq_right (mem_compl.mp hj),card_univ]
      _ = _ := by rw [prod_const,card_compl]

/-- Assignments with at least b hits, allowing a different target per row. -/
def many (p : J → Finset A) (b : ℕ) :=
  univ.filter fun f : J → A => b ≤ #{j | f j ∈ p j}

lemma many_count {p : J → Finset A} {u : ℕ} (bound : ∀ j, (p j).card ≤ u) (b : ℕ) :
    (many p b).card ≤ (Fintype.card J).choose b * (u^b * Fintype.card A ^ (Fintype.card J-b)) := by
  let sets := (univ : Finset J).powersetCard b
  have sub : many p b ⊆ sets.biUnion fun s => box s p := by
    intro f hf
    obtain ⟨s,le,eq⟩ := exists_subset_card_eq (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,
      box_mem.mpr fun j hj => (mem_filter.mp (le hj)).2⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have q : sets.card = (Fintype.card J).choose b := by simp only [sets,card_powersetCard,card_univ]
  rw [← q,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun s hs => ?_
  have e := (mem_powersetCard.mp hs).2
  rw [box_card,e]
  refine Nat.mul_le_mul_right _ ?_
  rw [← e,← prod_const]
  exact prod_le_prod fun j _ => bound j

lemma rare {p : J → Finset A} {u q b : ℕ} (bound : ∀ j, (p j).card ≤ u)
    (small : q*u ≤ Fintype.card A) (hb : b ≤ Fintype.card J) :
    q^b * (many p b).card ≤ (Fintype.card J).choose b * Fintype.card (J → A) := by
  refine (Nat.mul_le_mul_left _ (many_count bound b)).trans ?_
  rw [Nat.mul_left_comm,← Nat.mul_assoc (q^b),← mul_pow,Fintype.card_fun]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)).trans_eq ?_)
  rw [← pow_add,Nat.add_sub_of_le hb]

end PartialComposition.Quantum.Samples
