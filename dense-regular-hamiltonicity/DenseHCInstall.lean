module

public import DenseHCSegments

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} {p : Labels V I} {G F R : DGraph V} {f : V → V}

def Liftable (p : Labels V I) (F R : DGraph V) : Prop :=
  ∀ a : I, ∀ f, Completion p F f → OneCycle f →
    ∀ d : Segments f (fun i => EndRow F i ∧ p.row i = a), Hamiltonian (d.aux R)

/-- Rows not yet realized retain matching labels. Previously realized
transitions are never cut. -/
private theorem install_one [Finite V] {a : I} (hc : OneCycle f) (hf : Completion p F f)
    (lift : Liftable p F R) :
    ∃ g, Completion p F g ∧ OneCycle g ∧ (∀ i, EndRow F i → p.row i = a → R i (g i)) ∧
      (∀ i, p.row i ≠ a → g i = f i) := by
  let S := fun i => EndRow F i ∧ p.row i = a
  by_cases ne : ∃ i, S i
  · obtain ⟨d⟩ := Segments.exists_of_cycle hc ne
    obtain ⟨g,hg,he,hr⟩ := d.realize hc (lift a f hf hc d)
    refine ⟨g, ⟨hg.inj, ?_⟩, hg, fun i hi hai => (hr i ⟨hi,hai⟩).1, ?_⟩
    · intro i
      by_cases hi : S i
      · obtain ⟨_, j, hj, eq⟩ := hr i hi
        have hj' := (hf.2 j).resolve_left (hj.1 _)
        rw [eq]
        exact Or.inr ⟨hi.1, hj'.2.1, hi.2.trans (hj.2.symm.trans hj'.2.2)⟩
      · rw [he i hi]; exact hf.2 i
    · exact fun i hi => he i (fun h => hi h.2)
  · exact ⟨f,hf,hc,fun i hi hai => (ne ⟨i,hi,hai⟩).elim, fun _ _ => rfl⟩

theorem install [Fintype V] [Nonempty V] [Fintype I] (hsub : Contains G F)
    (hr : Contains G R) (hp : Partial F) (hb : Balanced p F) (hw : Wired p F)
    (lift : Liftable p F R) : Hamiltonian G := by
  have stage : ∀ T : Finset I, ∃ g, Completion p F g ∧ OneCycle g ∧
      ∀ i, EndRow F i → p.row i ∈ T → R i (g i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨g,hg,hc⟩ := hw.join hb hp
      exact ⟨g,hg,hc,fun _ _ h => (notMem_empty _ h).elim⟩
    | @insert a T _ ih =>
      obtain ⟨g,hg,hc,he⟩ := ih
      obtain ⟨w,hw',hc',ha,eq⟩ := install_one (a := a) hc hg lift
      refine ⟨w,hw',hc',?_⟩
      intro i hi hm
      by_cases hai : p.row i = a
      · exact ha i hi hai
      · rw [eq i hai]
        exact he i hi ((mem_insert.mp hm).resolve_left hai)
  obtain ⟨g,hg,hc,he⟩ := stage univ
  refine ⟨g, fun i => ?_, hc⟩
  rcases hg.2 i with edge|free
  · exact hsub i _ edge
  · exact hr i _ (he _ free.1 (mem_univ _))

/-- All loopless within-label transitions, with G available in full. -/
def virtual (G : DGraph V) (p : Labels V I) : DGraph V :=
  fun i j => G i j ∨ (i ≠ j ∧ p.row i = p.col j)

theorem virtual_contains (G : DGraph V) (p : Labels V I) : Contains (virtual G p) G :=
  fun _ _ h => Or.inl h

theorem virtual_of_wires [Fintype V] [Nontrivial V] (hsub : Contains G F)
    (hp : Partial F) (hb : Balanced p F) (hw : Wired p F) : Hamiltonian (virtual G p) := by
  obtain ⟨g,hg,hc⟩ := hw.join hb hp
  refine ⟨g, fun i => ?_, hc⟩
  rcases hg.2 i with h|h
  · exact Or.inl (hsub _ _ h)
  · refine Or.inr ⟨?_, h.2.2⟩
    intro he
    obtain ⟨j,hj⟩ := exists_ne i
    exact hj (hc (fun x => x = i) (fun x e => by rw [e, ← he]) _ rfl j)

end DenseHC.Factor
