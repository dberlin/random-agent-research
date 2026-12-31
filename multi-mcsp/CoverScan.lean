module

public import Reduction
import all Charge

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Finset Classical
variable {n : ℕ} {D : Type}
variable {S : (Fin n) → Finset D} {E : Finset (Finset (Fin n))} {A : Finset (Finset D)}

/-- A semantic test of two columns. No fan-out, parent-choice or minimal-row
    oracle is needed. Test both implications and exact complementation. -/
def incident (q f : Table D) :=
  (∀ b r, f b r → q b r) ∨ (∀ b r, q b r → f b r) ∨ q = neg f

def available (S : (Fin n) → Finset D) (E : Finset (Finset (Fin n))) (q : Table D) (i : (Fin n)) :=
  ∀ e ∈ E, incident q (edge S e) → i ∈ e

def first (S : (Fin n) → Finset D) (E : Finset (Finset (Fin n))) (q : Table D) (i : (Fin n)) :=
  available S E q i ∧ ∀ j : (Fin n), j < i → ¬ available S E q j

def recovered (S : (Fin n) → Finset D) (A : Finset (Finset D)) (E : Finset (Finset (Fin n)))
    (l : List (Table D)) := univ.filter fun i : (Fin n) =>
  ∃ q ∈ l.toFinset \ targets S A E, first S E q i

private lemma paid_scan (hs : Separates S) (hg : Graph E) {q : Table D} {e : Finset (Fin n)}
    (he : e ∈ E) (hq : Above S q e ∨ Owns S q e) :
    incident q (edge S e) ∧ ∀ v, Common S E q v → available S E q v := by
  constructor
  · rcases hq with h|⟨_,h⟩|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  intro v h t ht hit
  rcases hit with above|below|negated
  · exact h t ht (.inl above)
  · have ev := h e he hq
    rcases hq with above|⟨minimal,_⟩|negative
    · rwa [edge_eq hs hg ht he (below _ _ (above _ _ (min_row S e)))]
    · rwa [edge_eq hs hg ht he (below _ _ minimal)]
    · have hzero : q false ∅ := by rw [negative]; exact fun h => Bool.false_ne_true h.1
      exact (Bool.false_ne_true (below _ _ hzero).1).elim
  · exact h t ht (.inr (.inr negated))

lemma covers (hs : Separates S) (hg : Graph E) (ha : Dictionary S A)
    {l : List (Table D)} (legal : Program l) (reads : ∀ f ∈ targets S A E, Has l.toFinset f) :
    Cover E (recovered S A E l) := by
  intro e he
  have ready : edge S e ∈ targets S A E := mem_union_right _ (mem_image_of_mem (edge S) he)
  have mem := (reads _ ready).resolve_left (target_paid hs hg ha ready)
  obtain ⟨q,extra,use,v,common⟩ := paid_step hs hg ha he (legal.parents _ mem) rfl
  obtain ⟨hit,ok⟩ := paid_scan hs hg he use
  let F := univ.filter (available S E q)
  have hf : F.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,ok v common⟩⟩
  have good := (mem_filter.mp (F.min'_mem hf)).2
  refine ⟨F.min' hf,good e he hit,mem_filter.mpr ⟨mem_univ _,q,extra,good,?_⟩⟩
  intro j hj hav
  exact hj.not_ge (F.min'_le _ (mem_filter.mpr ⟨mem_univ _,hav⟩))

lemma price (hs : Separates S) (hg : Graph E) (ha : Dictionary S A)
    {l : List (Table D)} (reads : ∀ f ∈ targets S A E, Has l.toFinset f) :
    A.card + E.card + (recovered S A E l).card ≤ l.length := by
  have sub : targets S A E ⊆ l.toFinset :=
    fun f hf => (reads f hf).resolve_left (target_paid hs hg ha hf)
  have hle : (recovered S A E l).card ≤ (l.toFinset \ targets S A E).card := by
    have each (i : ↥(recovered S A E l)) := (mem_filter.mp i.property).2
    choose q hq least using each
    have inj : Function.Injective q := by
      intro i j h
      have hi := least i
      rw [h] at hi
      exact Subtype.ext (le_antisymm (le_of_not_gt fun lt => hi.2 _ lt (least j).1)
        (le_of_not_gt fun lt => (least j).2 _ lt hi.1))
    rw [← card_attach]
    exact (card_image_of_injective _ inj).symm.le.trans (card_le_card (image_subset_iff.mpr fun i _ => hq i))
  have bound := card_sdiff_add_card_eq_card sub
  rw [count_targets hs hg] at bound
  have len := List.toFinset_card_le (l:=l)
  omega

end Multi.CoverScan
