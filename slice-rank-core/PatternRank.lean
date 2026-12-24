module

public import RectPattern

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I F : Type} [Field F] {X : I → Type}

/-- The family need not be closed under refinement. -/
def Admits (R : Set (Pattern I)) (T : (∀ i, X i) → F) (l : ℕ) : Prop :=
  ∃ p : Fin l → Pattern I, (∀ j, p j ∈ R) ∧ Realizes T p

variable [Fintype I] [Nonempty I] [∀ i, Fintype (X i)] {R : Set (Pattern I)}

theorem exists_list (hr : R.Nonempty) (T : (∀ i, X i) → F) : ∃ l, Admits R T l := by
  obtain ⟨p, hp⟩ := hr
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨B, ⟨hb, _⟩, _⟩ := p.unique i
  let e := Fintype.equivFin (∀ i, X i)
  let f (y : ∀ i, X i) (C : Finset I) (x : ∀ i, X i) :=
    if ∀ k ∈ C, x k = y k then (if C = B then T y else 1) else 0
  refine ⟨_, fun _ => p, fun _ => hp, fun j => f (e.symm j), ?_, ?_⟩
  · intro j C _ x y same
    have eq : (∀ k ∈ C, x k = e.symm j k) ↔ (∀ k ∈ C, y k = e.symm j k) :=
      forall_congr' fun k => forall_congr' fun hk => by rw [same k hk]
    simp only [f, eq]
  · intro x
    rw [Finset.sum_eq_single (e x)]
    · simp [f, hb]
    · intro j _ ne
      have diff : ¬ ∀ k, x k = e.symm j k := by
        intro h
        exact ne (by rw [funext h, e.apply_symm_apply])
      obtain ⟨k, hk⟩ := not_forall.mp diff
      obtain ⟨C, ⟨hc, inC⟩, _⟩ := p.unique k
      exact Finset.prod_eq_zero hc (ite_eq_right fun h => hk (h k inC))
    · simp

def rank (hr : R.Nonempty) (T : (∀ i, X i) → F) : ℕ := Nat.find (exists_list hr T)

theorem ranked (hr : R.Nonempty) (T : (∀ i, X i) → F) : Admits R T (rank hr T) :=
  Nat.find_spec (exists_list hr T)

theorem rank_le (hr : R.Nonempty) {T : (∀ i, X i) → F} {l : ℕ} (h : Admits R T l) :
    rank hr T ≤ l := Nat.find_min' (exists_list hr T) h

theorem truncated (hr : R.Nonempty) (T : (∀ i, X i) → F) (S : ∀ i, Finset (X i)) (q : ℕ)
    (keep : ∀ l < q, ∀ p : Fin l → Pattern I, Realizes T p ↔ Realizes (Rect.keep S T) p) :
    min q (rank hr (Rect.keep S T)) = min q (rank hr T) := by
  apply le_antisymm
  · obtain ⟨p, ok, h⟩ := ranked hr T
    exact min_le_min_left q (rank_le hr ⟨p, ok, h.masked S⟩)
  · refine le_min (min_le_left _ _) ?_
    rcases lt_or_ge (rank hr (Rect.keep S T)) q with h | h
    · obtain ⟨p, ok, rep⟩ := ranked hr (Rect.keep S T)
      exact (min_le_right _ _).trans (rank_le hr ⟨p, ok, (keep _ h p).mpr rep⟩)
    · exact (min_le_left _ _).trans h

theorem map_rank_le (hr : R.Nonempty) (T : (∀ i, X i) → F) {E : Type} [Field E]
    (g : F →+* E) : rank hr (fun x => g (T x)) ≤ rank hr T := by
  obtain ⟨p, ok, f, dep, eq⟩ := ranked hr T
  refine rank_le hr ⟨p, ok, fun j B x => g (f j B x),
    fun j B h x y e => congrArg g (dep j B h x y e), fun x => ?_⟩
  simp only [eq x, map_sum, map_prod]

#print axioms exists_list
#print axioms truncated
#print axioms map_rank_le
end SliceCore.Block.Rectangular
