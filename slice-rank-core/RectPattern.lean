module

public import Patterns
public import RectBox

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical

variable {I J F : Type} {X : I → Type} [Field F] {l : ℕ}

def Realizes (T : (∀ i, X i) → F) (p : Fin l → Pattern I) : Prop :=
  ∃ f : Fin l → Finset I → (∀ i, X i) → F,
    (∀ j B, B ∈ (p j).parts → ∀ x y, (∀ i ∈ B, x i = y i) → f j B x = f j B y) ∧
    ∀ x, T x = ∑ j, ∏ B ∈ (p j).parts, f j B x

def Stable [Fintype I] [Fintype J] (T : J → (∀ i, X i) → F) (q : ℕ)
    (S : ∀ i, Finset (X i)) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q → ∀ p : Fin l → Pattern I,
    Realizes (fun x => ∑ j, c j * g (T j x)) p ↔
    Realizes (Rect.keep S (fun x => ∑ j, c j * g (T j x))) p

variable {T : (∀ i, X i) → F} {p : Fin l → Pattern I}

/-- Reindex the coordinates independently, preserving the prescribed blocks. -/
theorem Realizes.pull {Y : I → Type} (h : Realizes T p) (φ : ∀ i, Y i → X i) :
    Realizes (X := Y) (fun y => T (fun i => φ i (y i))) p := by
  obtain ⟨f, dep, eq⟩ := h
  refine ⟨fun j B y => f j B (fun i => φ i (y i)), ?_, fun y => eq _⟩
  exact fun j B hB x y e => dep j B hB _ _ fun i hi => congrArg (φ i) (e i hi)

/-- Mask each factor only on its own block. Every excluded coordinate
therefore kills a factor in each term, even for empty sides. -/
theorem Realizes.masked [Fintype I] (h : Realizes T p) (S : ∀ i, Finset (X i)) :
    Realizes (Rect.keep S T) p := by
  obtain ⟨f, dep, eq⟩ := h
  refine ⟨fun j B x => if ∀ i ∈ B, x i ∈ S i then f j B x else 0, ?_, ?_⟩
  · intro j B hB x y e
    have iff : (∀ i ∈ B, x i ∈ S i) ↔ ∀ i ∈ B, y i ∈ S i :=
      forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
    simp only [iff, dep j B hB x y e]
  · intro x
    unfold Rect.keep
    split
    · rename_i hx
      simp [hx, eq x]
    · rename_i hx
      obtain ⟨i, hi⟩ := not_forall.mp hx
      symm
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨B, ⟨hB, hiB⟩, _⟩ := (p j).unique i
      exact Finset.prod_eq_zero hB (ite_eq_right fun ok => hi (ok i hiB))

/-- Project a stable box on the product alphabet back to its original axes.
The box is chosen before the extension field and the combination. -/
theorem transfer [Fintype I] [Fintype J] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [Nonempty I] (T : J → (∀ i, X i) → F) (q b : ℕ)
    (core : ∀ (V : Type) [Fintype V] [Nonempty V] (U : J → Table I V F),
      ∃ S : I → Finset V, (∀ i, (S i).card ≤ b) ∧ Block.Stable U q S) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ b) ∧ Stable T q S := by
  obtain ⟨B, size, back⟩ := core _ (fun j => Rect.pad (T j))
  let S (i : I) := (B i).image fun w => w i
  refine ⟨S, fun i => Finset.card_image_le.trans (size i), ?_⟩
  intro E _ g c l hl p
  let U := fun x => ∑ j, c j * g (T j x)
  change Realizes U p ↔ Realizes (Rect.keep S U) p
  refine ⟨fun h => h.masked S, fun h => ?_⟩
  have padded : Realizes (X := fun _ => ∀ i, X i) (Rect.pad U) p := by
    apply (back E g c l hl p).mpr
    change Block.Realizes (restrictBox (Rect.pad U) B) p
    have e : restrictBox (Rect.pad U) B =
        Rect.keep (A := fun _ => ∀ i, X i) B (Rect.pad (Rect.keep S U)) := by
      funext x
      by_cases hx : ∀ i, x i ∈ B i
      · have ok : ∀ i, x i i ∈ S i := fun i => Finset.mem_image_of_mem _ (hx i)
        simp only [restrictBox, ite_eq_left hx, Rect.pad, Rect.keep, ite_eq_left ok]
      · simp [restrictBox, Rect.keep, hx]
    rw [e]
    exact (h.pull (Y := fun _ => ∀ i, X i) fun i w => w i).masked B
  simpa only [Rect.pad, Rect.embed, Function.update_self] using
    padded.pull (Y := X) (Rect.embed (V := X))

#print axioms transfer
end SliceCore.Block.Rectangular
