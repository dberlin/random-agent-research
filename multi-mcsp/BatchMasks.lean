module

public import Model

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

variable {D : Type} {I J : Type*} {l : List (Table D)}

/-- The disjunction of the indicators selected by a mask. -/
def unionOf (x : I → Table D) (S : Finset I) : Table D :=
  fun b r => ∃ i ∈ S, x i b r

/-- All masks outside `R` are already available. A smallest remaining mask
    needs only one OR, since deleting any of its indicators gives a smaller mask. -/
private theorem finishMasks (x : J → I → Table D) (R : Finset (J × Finset I))
    (hne : ∀ a ∈ R, a.2.Nonempty) (hl : Program l) (hx : ∀ j i, Has l.toFinset (x j i))
    (known : ∀ j S, (j, S) ∉ R → Has l.toFinset (unionOf (x j) S)) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ R.card ∧
      ∀ j S, Has (p ++ l).toFinset (unionOf (x j) S) := by
  induction R using Finset.strongInductionOn generalizing l with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exact ⟨[], hl, le_rfl, fun j S => known j S (notMem_empty _)⟩
    obtain ⟨⟨j, S⟩, ha, hmin⟩ := exists_min_image R (fun a => a.2.card) hR
    obtain ⟨i, hi⟩ := hne _ ha
    have prev := known j (S.erase i) fun h =>
      (card_erase_lt_of_mem hi).not_ge (hmin _ h)
    have step : Step l.toFinset (unionOf (x j) S) := by
      have add (T : Finset I) :
          unionOf (x j) (insert i T) = either (x j i) (unionOf (x j) T) := by
        funext b r; simp [unionOf, either]
      have gate := Step.disj (hx j i) prev
      rw [← add, insert_erase hi] at gate
      exact gate
    have keep {f : Table D} (hf : Has l.toFinset f) :
        Has (unionOf (x j) S :: l).toFinset f := by
      rw [List.toFinset_cons]
      exact hf.imp_right mem_insert_of_mem
    obtain ⟨p, hp, len, all⟩ := ih (R.erase (j, S)) (erase_ssubset ha)
      (fun a h => hne a (mem_erase.mp h).2) (.cons hl step)
      (fun k t => keep (hx k t)) (by
        intro k T h
        by_cases he : (k, T) = (j, S)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact .inr (by simp)
        · exact keep (known k T fun hm => h (mem_erase.mpr ⟨he, hm⟩)))
    refine ⟨p ++ [unionOf (x j) S], ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hp
    · rw [List.length_append, List.length_singleton, ← card_erase_add_one ha]
      exact Nat.succ_le_succ len
    · simpa only [List.append_assoc, List.singleton_append] using all

/-- Precompute every mask in each indexed batch, sharing the empty mask. -/
theorem parallelMasks [Fintype I] [Fintype J] (x : J → I → Table D) (hl : Program l)
    (hz : Has l.toFinset (fun _ _ => False)) (hx : ∀ j i, Has l.toFinset (x j i)) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ Fintype.card J * (2 ^ Fintype.card I - 1) ∧
      ∀ j S, Has (p ++ l).toFinset (unionOf (x j) S) := by
  let R := (univ : Finset J) ×ˢ (univ : Finset (Finset I)).erase ∅
  have size : R.card = Fintype.card J * (2 ^ Fintype.card I - 1) := by
    unfold R
    rw [card_product, card_erase_of_mem (mem_univ _),
      card_univ, card_univ, Fintype.card_finset]
  rw [← size]
  refine finishMasks x R (fun a ha => nonempty_iff_ne_empty.mpr
    (mem_erase.mp (mem_product.mp ha).2).1) hl hx ?_
  intro j S hs
  have e : S = ∅ := by simpa [R] using hs
  have eq : unionOf (x j) S = (fun _ _ => False) := by funext b r; simp [unionOf, e]
  rw [eq]; exact hz

/-- One batch costs at most one gate per nonempty subset, even for an empty index type. -/
theorem batchMasks [Fintype I] (x : I → Table D) (hl : Program l)
    (hz : Has l.toFinset (fun _ _ => False)) (hx : ∀ i, Has l.toFinset (x i)) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ 2 ^ Fintype.card I - 1 ∧
      ∀ S, Has (p ++ l).toFinset (unionOf x S) := by
  obtain ⟨p, hp, len, all⟩ := parallelMasks (fun _ : Unit => x) hl hz (fun _ => hx)
  exact ⟨p, hp, by simpa using len, all ()⟩

#check unionOf
#check batchMasks
#check parallelMasks
#print axioms batchMasks
#print axioms parallelMasks

end Multi.Lookup
end
