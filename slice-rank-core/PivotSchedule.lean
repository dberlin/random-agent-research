module

public import PivotCorrection

/-! Simultaneous pivot choice for the interpolation step of Theorem 32.
The alphabets may be different types. Only their labels are compared across edges. -/

@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport
open Classical Finset Module

namespace PivotSchedule
variable {I L F : Type*} {X : I → Type*} [Field F]

/-- Later choices may further restrict this set, but never enlarge it. -/
def Available (R : I → I → Prop) (label : ∀ i, X i → L)
    (S : Finset I) (P : ∀ i, Finset (X i)) (i : I) (x : X i) : Prop :=
  ∀ j ∈ S, R i j → ∀ z ∈ P j, label i x ≠ label j z

variable [∀ i, Fintype (X i)]

private theorem on_axes (R : I → I → Prop) (symm : ∀ {i j}, R i j → R j i)
    (irr : ∀ i, ¬ R i i) (label : ∀ i, X i → L)
    (V : ∀ i, Submodule F (X i → F)) (S : Finset I) :
    ∃ P : ∀ i, Finset (X i), ∀ i ∈ S,
      (∀ x ∈ P i, Available R label S P i x) ∧ (P i).card ≤ finrank F (V i) ∧
      ∃ c : X i → P i → F, ∀ x, Available R label S P i x →
        ∀ f ∈ V i, f x = ∑ z, c x z * f z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨P, hp⟩ := ih
    let A := univ.filter (Available R label S P a)
    obtain ⟨Q, hq, hd, c, hc⟩ := select_pivots (V a) A
    let P' := Function.update P a Q
    have at_a : P' a = Q := Function.update_self ..
    have old (j : I) (hj : j ∈ S) : P' j = P j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj ha) _ _
    have shrink (i : I) (x : X i) (hx : Available R label (insert a S) P' i x) :
        Available R label S P i x := by
      intro j hj h z hz
      exact hx j (mem_insert_of_mem hj) h z (by rw [old j hj]; exact hz)
    refine ⟨P', ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hiOld
    · rw [at_a]
      refine ⟨?_, hd, c, ?_⟩
      · intro x hx j hj h z hz
        have hj' := mem_of_mem_insert_of_ne hj (show j ≠ _ from fun e => irr _ (e ▸ h))
        rw [old j hj'] at hz
        exact (mem_filter.mp (hq hx)).2 j hj' h z hz
      · intro x hx
        exact hc x (mem_filter.mpr ⟨mem_univ _, shrink _ _ hx⟩)
    · obtain ⟨keep, dim, coeff, agree⟩ := hp i hiOld
      rw [old i hiOld]
      refine ⟨?_, dim, coeff, fun x hx => agree x (shrink _ _ hx)⟩
      intro x hx j hj h z hz
      rcases mem_insert.mp hj with rfl | hj
      · rw [at_a] at hz
        exact Ne.symm ((mem_filter.mp (hq hz)).2 i hiOld (symm h) x hx)
      · rw [old j hj] at hz
        exact keep x hx j hj h z hz

/-- The final available alphabets contain the pivots, and the same pivots
interpolate each prescribed space everywhere on those alphabets. -/
theorem simultaneous [Fintype I] (R : I → I → Prop) (symm : ∀ {i j}, R i j → R j i)
    (irr : ∀ i, ¬ R i i) (label : ∀ i, X i → L) (V : ∀ i, Submodule F (X i → F)) :
    ∃ P : ∀ i, Finset (X i), ∃ c : ∀ i, X i → P i → F,
      (∀ i, ∀ x ∈ P i, Available R label univ P i x) ∧
      (∑ i, (P i).card) ≤ ∑ i, finrank F (V i) ∧
      ∀ i, ∀ x, Available R label univ P i x → ∀ f ∈ V i, f x = ∑ z, c i x z * f z := by
  obtain ⟨P, h⟩ := on_axes R symm irr label V univ
  choose c hc using fun i => (h i (mem_univ i)).2.2
  exact ⟨P, c, fun i => (h i (mem_univ i)).1,
    sum_le_sum (fun i hi => (h i hi).2.1), hc⟩

#check simultaneous
#print axioms simultaneous
end PivotSchedule
end SliceCore.TensorTransport
