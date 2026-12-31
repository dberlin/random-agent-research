module

public import DenseHCWires

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V : Type} {f : V → V} {S : V → Prop}

/-- Cut immediately after each row in S. Each segment is named by its last
vertex. The first vertex is the old successor of some (possibly other) cut. -/
structure Segments (f : V → V) (S : V → Prop) where
  stop : V → Subtype S
  atCut : ∀ i, ∀ hi : S i, stop i = ⟨i,hi⟩
  forward : ∀ i, ¬ S i → stop i = stop (f i)
  order : Equiv.Perm (Subtype S)
  next : ∀ i : Subtype S, order i = stop (f i)

namespace Segments

private def advance (f : V → V) (S : V → Prop) (j i : V) := ¬ S i ∧ f i = j

private theorem wf (hc : OneCycle f) (ne : ∃ i, S i) : WellFounded (advance f S) := by
  obtain ⟨a,ha⟩ := ne
  have here : ∀ i, S i → Acc (advance f S) i := fun i hi =>
    Acc.intro i fun _ h => (h.1 hi).elim
  have closed : Closed f (fun i => ¬ Acc (advance f S) i) := by
    intro i hi hfi
    apply hi
    apply Acc.intro
    rintro _ ⟨_,rfl⟩
    exact hfi
  constructor
  intro i
  by_contra hi
  exact hc _ closed i hi a (here _ ha)

theorem exists_of_cycle [Finite V] (hc : OneCycle f) (ne : ∃ i, S i) :
    Nonempty (Segments f S) := by
  let step := fun (i : V) (recCall : ∀ j, advance f S j i → Subtype S) =>
    if hi : S i then ⟨i,hi⟩ else recCall (f i) ⟨hi,rfl⟩
  let stop : V → Subtype S := (wf hc ne).fix (C := fun _ => Subtype S) step
  have atCut : ∀ i, ∀ hi : S i, stop i = ⟨i,hi⟩ := by
    intro i hi
    unfold stop
    rw [WellFounded.fix_eq]
    simp only [step, dite_eq_left hi]
  have forward : ∀ i, ¬ S i → stop i = stop (f i) := by
    intro i hi
    unfold stop
    rw [WellFounded.fix_eq]
    simp only [step, dite_eq_right hi]
  let next := fun i : Subtype S => stop (f i)
  have surj : Function.Surjective next := by
    intro j
    by_contra hn
    have closed : Closed f (fun i => stop i ≠ j) := by
      intro i hi
      by_cases h : S i
      · exact fun e => hn ⟨⟨i,h⟩, e⟩
      · rw [← forward i h]; exact hi
    exact hc _ closed (f j) (fun e => hn ⟨j,e⟩) j (atCut j j.2)
  exact ⟨⟨stop, atCut, forward, Equiv.ofBijective next
    ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩⟩

variable (d : Segments f S)

def first (i : Subtype S) : V := f (d.order.symm i)

theorem first_stop (i : Subtype S) : d.stop (d.first i) = i := by
  rw [first, ← d.next, Equiv.apply_symm_apply]

theorem first_inj : Function.Injective d.first :=
  Function.LeftInverse.injective d.first_stop

theorem first_range (i : Subtype S) : d.first (d.order i) = f i := by
  rw [first, Equiv.symm_apply_apply]

noncomputable def replace (g : Subtype S → Subtype S) (i : V) : V :=
  if hi : S i then d.first (g ⟨i,hi⟩) else f i

theorem replace_cycle (hc : OneCycle f) (g : Subtype S → Subtype S) (hg : OneCycle g) :
    OneCycle (d.replace g) := by
  intro P hP i hi j
  have along : ∀ v, P v → P (d.stop v) := by
    intro v hv
    induction v using (wf hc (show ∃ a, S a from ⟨d.stop i, (d.stop i).2⟩)).induction with
    | h v ih =>
      by_cases hs : S v
      · rw [d.atCut v hs]; exact hv
      · rw [d.forward v hs]
        exact ih _ ⟨hs, rfl⟩ (by simpa only [replace, dite_eq_right hs] using hP v hv)
  have advanceP : ∀ a : Subtype S, P a → P (d.first (g a)) := by
    intro a ha
    simpa only [replace, dite_eq_left a.2] using hP a ha
  have closed : Closed g (fun a => P a) := by
    intro a ha
    simpa only [d.first_stop] using along _ (advanceP a ha)
  have all : ∀ a : Subtype S, P a := hg _ closed _ (along i hi)
  have orig : Closed f P := by
    intro a ha
    by_cases h : S a
    · obtain ⟨b, hb⟩ := hg.surj (d.order ⟨a,h⟩)
      have he := advanceP b (all b)
      rw [hb, d.first_range] at he
      exact he
    · simpa only [replace, dite_eq_right h] using hP a ha
  exact hc _ orig i hi j

/-- Loopless digraph on the segments for the current label. -/
def aux (G : DGraph V) : DGraph (Subtype S) := fun i j => i ≠ j ∧ G i (d.first j)

theorem realize (hc : OneCycle f) {G : DGraph V} (h : Hamiltonian (d.aux G)) :
    ∃ f' : V → V, OneCycle f' ∧ (∀ i, ¬ S i → f' i = f i) ∧
      ∀ i, S i → G i (f' i) ∧ ∃ j, S j ∧ f' i = f j := by
  obtain ⟨g, he, hg⟩ := h
  refine ⟨d.replace g, d.replace_cycle hc g hg, ?_, ?_⟩
  · intro i hi; exact dite_eq_right hi
  · intro i hi
    rw [replace, dite_eq_left hi]
    exact ⟨(he ⟨i,hi⟩).2, _, (d.order.symm (g ⟨i,hi⟩)).2, rfl⟩

end Segments
end DenseHC.Factor
