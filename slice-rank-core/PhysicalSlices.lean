module

public import Family
public import Recursion

@[expose] public section
noncomputable section
namespace SliceCore
open Classical
variable {I V F : Type} [Field F] {k : ℕ}

/-- Lemma 5. The minimum is witnessed even for the empty support. -/
theorem Support.Ordered.rank_iff [Finite I] [Finite V] {G : Support I V} (ord : G.Ordered) :
    HasRank (G.table F) k ↔ (∃ C, G.Covers C ∧ C.card = k) ∧
      ∀ C, G.Covers C → k ≤ C.card := by
  constructor
  · rintro ⟨⟨D⟩, low⟩
    have lower (C) (h : G.Covers C) : k ≤ C.card := by
      obtain ⟨d, _⟩ := h.decompose F rfl
      exact low _ ⟨d⟩
    obtain ⟨C, le, hit⟩ := ord.exists_cover D
    exact ⟨⟨C, hit, le_antisymm le (lower C hit)⟩, lower⟩
  · rintro ⟨⟨C, hit, size⟩, low⟩
    obtain ⟨D, _⟩ := hit.decompose F size
    refine ⟨⟨D⟩, ?_⟩
    rintro l ⟨d⟩
    obtain ⟨B, le, h⟩ := ord.exists_cover d
    exact (low B h).trans le

namespace Rect
variable {A B : I → Type} {slot : Fin k → I}

private theorem pull_feasible (f : ∀ i, B i → A i) {T : (∀ i, A i) → F}
    (h : Feasible T slot) : Feasible (fun x => T (fun i => f i (x i))) slot := by
  obtain ⟨D, rfl⟩ := h
  exact ⟨⟨D.slot, fun j v => D.factor j (f _ v), fun j x => D.rest j (fun i => f i (x i)),
    fun j x y same => D.away j _ _ (fun i hi => congrArg (f i) (same i hi)),
    fun x => D.eq_sum (fun i => f i (x i))⟩, rfl⟩

/-- A physical box may have empty sides. Using zero extension preserves even
an ordered, possibly empty, direction list, not merely its optimal length. -/
theorem physical_iff [Fintype I] (S : ∀ i, Finset (A i)) (T : (∀ i, A i) → F) :
    Feasible (keep S T) slot ↔
      Feasible (A := fun i => ↥(S i)) (fun x => T (fun i => (x i).val)) slot := by
  constructor
  · intro h
    have cut := pull_feasible (B := fun i => ↥(S i)) (fun _ v => v.val) h
    have eq (x : ∀ i, ↥(S i)) : keep S T (fun i => (x i).val) = T (fun i => (x i).val) :=
      ite_eq_left (fun i => (x i).property)
    rwa [funext eq] at cut
  · intro h
    by_cases inside : ∀ i, (S i).Nonempty
    · choose a ha using inside
      let f (i : I) (v : A i) : ↥(S i) := if hv : v ∈ S i then ⟨v,hv⟩ else ⟨a i,ha i⟩
      have h' := masked (pull_feasible f h) S
      have eq : keep S (fun x => T (fun i => (f i (x i)).val)) = keep S T := by
        funext x
        by_cases hx : ∀ i, x i ∈ S i
        · simp [keep, hx, f]
        · simp [keep, hx]
      rwa [eq] at h'
    · refine ⟨⟨slot, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => rfl, ?_⟩, rfl⟩
      intro x
      have outside : ¬∀ i, x i ∈ S i := fun hx => inside fun i => ⟨_,hx i⟩
      simp [keep, outside]

#check physical_iff
#print axioms physical_iff
end Rect
#check Support.Ordered.rank_iff
#print axioms Support.Ordered.rank_iff
end SliceCore
