module

public import PachPlackett
public import PlackettSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Finset
variable {ι : Type} [DecidableEq ι] {I : Finset ι}

abbrev remaining (i j : ↥I) := rest I i.val j.val

def leftIndex (i j : ↥I) : Fin 2 → ↥I := ![i,j]

def remainingIndex (i j : ↥I) (k : ↥(remaining i j)) : ↥I :=
  ⟨k.val,rest_subset _ _ _ k.property⟩

lemma others (i j : ↥I) (k : ↥(remaining i j)) :
    remainingIndex i j k ≠ i ∧ remainingIndex i j k ≠ j := by
  obtain ⟨hj,hi,_⟩ := (show k.val ≠ j.val ∧ k.val ≠ i.val ∧ k.val ∈ I by
    simpa only [remaining,rest,mem_erase] using k.property)
  exact ⟨fun e => hi (congrArg Subtype.val e),fun e => hj (congrArg Subtype.val e)⟩

lemma pivot_bijective (i j : ↥I) (ne : i ≠ j) :
    Function.Bijective (Sum.elim (leftIndex i j) (remainingIndex i j)) := by
  constructor
  · rintro (a|a) (b|b) h
    · fin_cases a <;> fin_cases b
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl
    · fin_cases a
      · exact ((others i j b).1 h.symm).elim
      · exact ((others i j b).2 h.symm).elim
    · fin_cases b
      · exact ((others i j a).1 h).elim
      · exact ((others i j a).2 h).elim
    · have e := congrArg (fun k : ↥I => k.val) h
      exact congrArg Sum.inr (Subtype.ext e)
  · intro k
    by_cases hi : k = i
    · exact ⟨.inl 0,hi.symm⟩
    by_cases hj : k = j
    · exact ⟨.inl 1,hj.symm⟩
    have hk : k.val ∈ remaining i j := by
      simp only [remaining,rest,mem_erase]
      exact ⟨fun e => hj (Subtype.ext e),fun e => hi (Subtype.ext e),k.property⟩
    exact ⟨.inr ⟨k.val,hk⟩,rfl⟩

def pivot (i j : ↥I) (ne : i ≠ j) : Fin 2 ⊕ ↥(remaining i j) ≃ ↥I :=
  Equiv.ofBijective _ (pivot_bijective i j ne)

lemma remaining_size (i j : ↥I) (ne : i ≠ j) : I.card = 2 + (remaining i j).card := by
  simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin] using
    (Fintype.card_congr (pivot i j ne)).symm

end PachSelection.Orthant.Flux
