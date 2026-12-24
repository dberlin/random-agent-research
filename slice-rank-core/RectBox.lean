module

public import Box
public import Lower

@[expose] public section
noncomputable section
namespace SliceCore
open Classical

variable {I F : Type} [Field F] [Fintype I] {k : ℕ}

namespace Rect
variable {A : I → Type} {T : (∀ i, A i) → F}

def Feasible (T : (∀ i, A i) → F) (slot : Fin k → I) :=
  ∃ D : Decomp T k, D.slot = slot

/-- Zero extension keeps the domain fixed even when an entire axis is deleted. -/
def keep (S : ∀ i, Finset (A i)) (T : (∀ i, A i) → F) (x : ∀ i, A i) :=
  if ∀ i, x i ∈ S i then T x else 0

theorem masked {slot : Fin k → I} (D : Feasible T slot) (S : ∀ i, Finset (A i)) :
    Feasible (keep S T) slot := by
  obtain ⟨D, rfl⟩ := D
  let P (i : I) (v : A i) := v ∈ S i
  let f (j : Fin k) (v : A (D.slot j)) := if P (D.slot j) v then D.factor j v else 0
  let g (j : Fin k) (x : ∀ i, A i) := if ∀ i, i ≠ D.slot j → P i (x i) then D.rest j x else 0
  refine ⟨⟨D.slot, f, g, ?_, ?_⟩, rfl⟩
  · intro j x y hh
    have e : (∀ i, i ≠ D.slot j → P i (x i)) ↔ (∀ i, i ≠ D.slot j → P i (y i)) := by
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hh i hi]
    simp only [g, e, D.away j x y hh]
  · intro x
    unfold keep
    split
    · rename_i h
      rw [D.eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [f, g, P, h]
    · rename_i h
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : P (D.slot j) (x (D.slot j))
      · have oth : ¬∀ i, i ≠ D.slot j → P i (x i) := by
          intro ho
          apply h
          intro i
          by_cases e : i = D.slot j
          · subst i; exact hj
          · exact ho i e
        simp [g, oth]
      · simp [f, hj]

omit [Fintype I] in
private theorem project {slot : Fin k → I} (h : Feasible T slot) :
    Feasible (A := fun _ => ∀ i, A i) (pad T) slot := by
  obtain ⟨D, rfl⟩ := h
  let d := extend D
  exact ⟨⟨d.slot, d.factor, d.rest, d.away, d.eq_sum⟩, rfl⟩

omit [Fintype I] in
private theorem uniform {V : Type} {U : (I → V) → F} {slot : Fin k → I}
    (h : Feasible (A := fun _ => V) U slot) : SliceCore.Feasible U slot := by
  obtain ⟨D, rfl⟩ := h
  exact ⟨⟨D.slot, D.factor, D.rest, D.away, D.eq_sum⟩, rfl⟩

variable [∀ i, Nonempty (A i)]

omit [Fintype I] in
private theorem narrow {slot : Fin k → I} (h : SliceCore.Feasible (pad T) slot) :
    Feasible T slot := by
  obtain ⟨D, rfl⟩ := h
  exact ⟨restrict D, rfl⟩

variable [∀ i, Fintype (A i)]

/-- Project selected product letters back to original positions, without paying
for repetitions or moving the field quantifier ahead of box selection. -/
theorem family_core {J : Type} [Fintype J] (T : J → (∀ i, A i) → F) (k : ℕ) :
    ∃ S : ∀ i, Finset (A i),
      (∀ s, (S s).card ≤ Fintype.card J * bound k (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E) (l : ℕ) (slot : Fin l → I),
      let U := fun x => ∑ j, a j * g (T j x)
      (Feasible U slot → Feasible (keep S U) slot) ∧
      (l < k → Feasible (keep S U) slot → Feasible U slot) := by
  obtain ⟨B, size, back⟩ := joint_core (fun j => pad (T j)) k
  let S (i : I) := (B i).image fun w => w i
  refine ⟨S, fun i => Finset.card_image_le.trans (size i), ?_⟩
  intro E _ g a l slot
  let U := fun x => ∑ j, a j * g (T j x)
  refine ⟨fun h => masked h S, ?_⟩
  intro hl h
  apply narrow
  apply (back E g a l slot).2 hl
  change SliceCore.Feasible (restrictBox (pad U) B) slot
  have e : restrictBox (pad U) B =
      keep (A := fun _ => ∀ i, A i) B (pad (keep S U)) := by
    funext x
    by_cases hx : ∀ i, x i ∈ B i
    · have ok : ∀ i, x i i ∈ S i := fun i => Finset.mem_image_of_mem _ (hx i)
      simp only [restrictBox, ite_eq_left hx, pad, keep, ite_eq_left ok]
    · simp [restrictBox, keep, hx]
  rw [e]
  exact uniform (masked (project h) B)

theorem core (T : (∀ i, A i) → F) (k : ℕ) :
    ∃ S : ∀ i, Finset (A i), (∀ s, (S s).card ≤ bound k (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (l : ℕ) (slot : Fin l → I),
      (Feasible (fun x => g (T x)) slot → Feasible (keep S (fun x => g (T x))) slot) ∧
      (l < k → Feasible (keep S (fun x => g (T x))) slot → Feasible (fun x => g (T x)) slot) := by
  obtain ⟨S, size, pres⟩ := family_core (fun _ : Unit => T) k
  refine ⟨S, by simpa using size, ?_⟩
  intro E _ g l slot
  simpa using pres E g (fun _ => 1) l slot

theorem exact_box (rank : HasRank T k) :
    ∃ S : ∀ i, Finset (A i), (∀ s, (S s).card ≤ bound k (Fintype.card I - 1)) ∧
      HasRank (keep S T) k := by
  obtain ⟨S, size, keepS⟩ := core T k
  refine ⟨S, size, ?_, ?_⟩
  · obtain ⟨D⟩ := rank.1
    obtain ⟨D', _⟩ := (keepS F (RingHom.id F) k D.slot).1 ⟨D, rfl⟩
    exact ⟨D'⟩
  · rintro l ⟨D⟩
    by_contra! lt
    obtain ⟨D', _⟩ := (keepS F (RingHom.id F) l D.slot).2 lt ⟨D, rfl⟩
    exact lt.not_ge (rank.2 l ⟨D'⟩)
end Rect

/-- The lower-bound support restriction is the very same coordinate operation. -/
theorem Support.table_box {V : Type} (G : Support I V) (S : I → Finset V) :
    (G.box S).table F = restrictBox (G.table F) S := by
  funext x
  by_cases h : ∀ i, x i ∈ S i <;> simp [Support.table, Support.box, restrictBox, h]

#print axioms Rect.family_core
#print axioms Rect.core
#print axioms Rect.exact_box
#print axioms Support.table_box
end SliceCore
