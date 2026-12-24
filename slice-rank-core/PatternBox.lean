module

public import UniversalRow
public import Restore
public import RectPattern

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I J V F : Type} [Field F] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

theorem uniform_box (T : J → Table I V F) (q : ℕ) :
    ∃ S : I → Finset V, (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      Stable T q S := by
  cases q with
  | zero => exact ⟨fun _ => ∅, by simp, fun _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ t =>
    have full : Stable T (t+1) (fun _ => Finset.univ) := by
      intro E _ g c l _ p
      have eq (U : Table I V E) : restrictBox U (fun _ => Finset.univ) = U := by
        funext x; simp [restrictBox]
      rw [eq]
    suffices ∃ S : I → Finset V, (∀ i ∈ (Finset.univ : Finset I), (S i).card ≤
        Fintype.card J * cost (t+1) (Fintype.card I - 1)) ∧ Stable T (t+1) S by
      simpa only [Finset.mem_univ, forall_true_left] using this
    apply minimum_box (Stable T (t+1)) full
    intro S keep s _ large
    obtain ⟨u, hu, comp⟩ := universal_row (fun j => restrictBox (T j) S) s (S s) t large
    refine ⟨u, hu, ?_⟩
    intro E _ g c l hl p
    let U := fun x => ∑ j, c j * g (T j x)
    have eq : (fun x => ∑ j, c j * g (restrictBox (T j) S x)) = restrictBox U S := by
      funext x
      by_cases h : ∀ i, x i ∈ S i <;> simp [restrictBox, U, h]
    have h : Complete (restrictBox U S) s u t := by rw [← eq]; exact comp E g c
    rw [erase_box]
    exact (keep E g c l hl p).trans (restore h (Nat.le_of_lt_succ hl) p)

namespace Rectangular
variable [Nonempty I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- A single box works before the field, combination and ordered list of partitions are chosen. -/
theorem pattern_box (T : J → (∀ i, X i) → F) (q : ℕ) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      Stable T q S :=
  transfer T q _ fun _ _ _ U => uniform_box U q

#check pattern_box
#print axioms uniform_box
#print axioms pattern_box
end Rectangular
end SliceCore.Block
