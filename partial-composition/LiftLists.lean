module

public import LiftConjunctions

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset
open scoped Classical
variable {I T : Type} [Fintype I] [Fintype T]

/-- Variable-width signed terms, including contradictory/empty terms and
    repeated indices. Width counts the distinct literals in each term. -/
theorem lists {w : ℕ} {f : Promise (Cube I)} (F : T → Finset (I × Bool)) (color : T → Bool)
    (width : ∀ t, (F t).card ≤ w)
    (unique : ∀ z b, f z = some b → ∃ t, (∀ p ∈ F t, z p.1 = p.2) ∧ color t = b ∧
      ∀ u, (∀ p ∈ F u, z p.1 = p.2) → u = t) : Upper f (Fintype.card T * 4^w) := by
  by_cases empty : ∃ t, F t = ∅
  · obtain ⟨t,e⟩ := empty
    have h : UniqueTerms f (fun _ : Unit => (Empty.elim : Empty → I))
        (fun _ _ => true) (fun _ => color t) := by
      intro z b a
      obtain ⟨u,_,c,l⟩ := unique z b a
      exact ⟨(),(fun j => j.elim),(congrArg color (l t (by simp [e]))).trans c,
        fun q _ => Subsingleton.elim _ _⟩
    have g := conjunctions h
    have pos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨t⟩
    apply g.mono
    simp only [Fintype.card_unit,Fintype.card_empty,pow_zero,mul_one]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  push Not at empty
  have pad (t) : ∃ a : Fin w → ↥(F t), Function.Surjective a := by
    have _ : Nonempty ↥(F t) := (empty t).to_subtype
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(F t) ≤ Fintype.card (Fin w) by simpa using width t)
    exact ⟨Function.invFun e,fun u => ⟨e u,Function.leftInverse_invFun e.injective u⟩⟩
  choose p hit using pad
  have h : UniqueTerms f (fun t j => (p t j).val.1) (fun t j => (p t j).val.2) color := by
    intro z b a
    obtain ⟨t,g,c,l⟩ := unique z b a
    refine ⟨t,(fun j => g _ (p t j).property),c,fun u hu => l u ?_⟩
    intro v hv
    obtain ⟨j,hj⟩ := hit u ⟨v,hv⟩
    have q : z (p u j).val.1 = (p u j).val.2 := hu j
    rw [hj] at q
    exact q
  simpa only [Fintype.card_fin] using conjunctions h

end PartialComposition.Pattern
