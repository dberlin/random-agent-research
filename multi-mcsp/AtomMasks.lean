module

public import AtomHash
public import BinaryTable

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset Lookup Classical

/-- One row per actual subset, not one row per ordered list of elements.
    The same ranking is used to allocate middle-weight addresses. -/
def masks (w lo hi : ℕ) := (univ : Finset (Fin (2^w))).filter fun x =>
  lo ≤ (binaryCode w x.val).card ∧ (binaryCode w x.val).card ≤ hi

def rank {b : ℕ} (S : Finset (Fin b)) (x : Fin b) := (S.filter fun i => i.val < x.val).card

lemma rank_lt {b : ℕ} {S : Finset (Fin b)} {x : Fin b} (hx : x ∈ S) : rank S x < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => Nat.lt_irrefl x.val (mem_filter.mp (h hx)).2⟩

lemma rank_increases {b : ℕ} {S : Finset (Fin b)} {x y : Fin b} (hx : x ∈ S)
    (lt : x.val < y.val) : rank S x < rank S y := by
  apply card_lt_card
  refine ⟨fun j hj => ?_,fun h => Nat.lt_irrefl x.val (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2⟩
  obtain ⟨mem,le⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem,le.trans lt⟩

def number {b : ℕ} (S : Finset (Fin b)) : ↥S ≃ Fin S.card :=
  Equiv.ofBijective (fun x => ⟨rank S x.val,rank_lt x.property⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y same
      have eq : rank S x.val = rank S y.val := congrArg Fin.val same
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt fun lt => (rank_increases y.property lt).ne eq.symm)
        (le_of_not_gt fun lt => (rank_increases x.property lt).ne eq),by simp⟩)

def select {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) := ((number S).symm i).val

lemma selected {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) :
    select S i ∈ S ∧ rank S (select S i) = i.val :=
  ⟨((number S).symm i).property,congrArg Fin.val ((number S).apply_symm_apply i)⟩

lemma binary_full {w : ℕ} (W : Finset (Fin w)) : ∃ u : Fin (2^w), binaryCode w u.val = W := by
  let code := fun u : Fin (2^w) => binaryCode w u.val
  have inj : Function.Injective code := fun x y h => Fin.ext (binaryCode_inj x.isLt y.isLt h)
  exact ((Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,by simp⟩).2 W

lemma middle_size (d : ℕ) : (masks d (d/2) (d/2)).card = d.choose (d/2) := by
  trans ((univ : Finset (Fin d)).powersetCard (d/2)).card
  · refine card_bij (fun i _ => binaryCode d i.val) ?_
      (fun i _ j _ h => Fin.ext (binaryCode_inj i.isLt j.isLt h)) ?_
    · intro i hi
      obtain ⟨a,b⟩ := (mem_filter.mp hi).2
      exact mem_powersetCard.mpr ⟨subset_univ _,le_antisymm b a⟩
    · intro W hW
      obtain ⟨u,rfl⟩ := binary_full W
      have eq := (mem_powersetCard.mp hW).2
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,eq.ge,eq.le⟩,rfl⟩
  rw [card_powersetCard,card_univ,Fintype.card_fin]

end Multi.UnorderedGap.Atoms
