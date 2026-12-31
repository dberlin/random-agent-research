module

public import DenseHCWitness

@[expose] public section

namespace DenseHC.Factor.Phase
open Finset
open scoped Classical

variable {V I : Type} {d : Phase V I} {Q W : DGraph V} {p : I} {r s : ℕ} {i j h : V}

def Reach (d : Phase V I) (Q : DGraph V) (p : I) (r : ℕ) (v : I) :=
  ∃ W, d.Witness Q p v r W

def Free (d : Phase V I) (Q : DGraph V) (p : I) (r : ℕ) (i : V) :=
  ∃ W, d.Witness Q p (d.child.row i) r W ∧ EndRow W i

theorem Reach.mono {v : I} (hr : d.Reach Q p r v) (le : r ≤ s) : d.Reach Q p s v := by
  obtain ⟨F,hf⟩ := hr
  exact ⟨F,hf.mono le⟩

theorem Free.mono (hr : d.Free Q p r i) (le : r ≤ s) : d.Free Q p s i := by
  obtain ⟨F,hf,hi⟩ := hr
  exact ⟨F,hf.mono le,hi⟩

theorem Free.reach (hr : d.Free Q p r i) : d.Reach Q p r (d.child.row i) := by
  obtain ⟨F,hf,_⟩ := hr
  exact ⟨F,hf⟩

/-- For a non-frozen row that was unoccupied in both directions in Q we
require a history in which it is also unoccupied in both directions. -/
def Ready (d : Phase V I) (Q : DGraph V) (p : I) (r : ℕ) (i : V) :=
  ∃ W, d.Witness Q p (d.child.row i) r W ∧ EndRow W i ∧ (Isolate Q i → StartCol W i)

theorem Ready.mono (hr : d.Ready Q p r i) (le : r ≤ s) : d.Ready Q p s i := by
  obtain ⟨F,hf,hi,hc⟩ := hr
  exact ⟨F,hf.mono le,hi,hc⟩

theorem Ready.free (hr : d.Ready Q p r i) : d.Free Q p r i := by
  obtain ⟨F,hf,hi,_⟩ := hr
  exact ⟨F,hf,hi⟩

variable [Fintype V]

/-- Delete and replace an occupied head. The new free tail has exactly the
required child's deficit, regardless of the location of the other copies. -/
theorem reroute (w : d.Witness Q p (d.child.row i) r W) (free : EndRow W i)
    (edge : d.New i j) (ne : i ≠ j) (safe : StartCol W i ∨ EndRow W j)
    (old : W h j) (orig : Q h j) : d.Ready Q p (r + 2) h := by
  have hf := (w.valid.colNew edge.2.1 old).1
  have valid := w.valid.delete hf j
  have hd := drop_free w.valid.forest.toPartial old
  have si : EndRow (dropArc W h j) i := fun _ e => free _ e.1
  have safe' : StartCol (dropArc W h j) i ∨ EndRow (dropArc W h j) j :=
    safe.imp (fun h' _ e => h' _ e.1) (fun h' _ e => h' _ e.1)
  have diff : h ≠ i := fun eq => free _ (eq ▸ old)
  refine ⟨addArc (dropArc W h j) i j,
    ⟨valid.insert edge si hd.2 ne safe', (w.near.drop h j).add i j,?_⟩,
    (add_ends _ _ _ _).mpr ⟨hd.1,diff⟩,fun iso => (iso.1 _ orig).elim⟩
  intro S
  rw [deficit_add _ _ si hd.2,deficit_drop _ _ w.valid.forest.toPartial old,w.delta]
  ring

/-- All usable exits either immediately enlarge the reached set or lead to a
specific old outgoing arc with a newly exposed tail. -/
theorem usable (w : d.Witness Q p (d.child.row i) r W) (free : EndRow W i)
    (edge : d.New i j) (ne : i ≠ j) (safe : StartCol W i ∨ EndRow W j)
    (unchanged : ∀ a, W a j ↔ Q a j) (miss : ¬ d.Reach Q p (r + 2) (d.child.col j)) :
    ∃ a, Q a j ∧ d.Ready Q p (r + 2) a := by
  by_cases empty : StartCol W j
  · exact (miss ⟨_,(w.insert edge rfl free empty ne safe).mono (Nat.le_succ _)⟩).elim
  simp only [StartCol,not_forall,not_not] at empty
  obtain ⟨a,ha⟩ := empty
  have orig := (unchanged _).mp ha
  exact ⟨a,orig,reroute w free edge ne safe ha orig⟩

omit [Fintype V] in
/-- Pool the changed rows and columns of a single chosen witness per reached
child. They account for at most twice the number of edits per child. -/
theorem child_witnesses [Fintype I] (S : I → Prop) (reached : ∀ v, S v → d.Reach Q p r v) :
    ∃ B : Finset V, B.card ≤ Fintype.card I * (2 * r) ∧ ∀ v, S v →
    ∃ W, d.Witness Q p v r W ∧ ∀ i, i ∉ B → ∀ j, (W i j ↔ Q i j) ∧ (W j i ↔ Q j i) := by
  have ex : ∀ v, ∃ Z : Finset V, Z.card ≤ 2 * r ∧ (S v → ∃ W,
      d.Witness Q p v r W ∧ ∀ i, i ∉ Z → ∀ j, (W i j ↔ Q i j) ∧ (W j i ↔ Q j i)) := by
    intro v
    by_cases hv : S v
    · obtain ⟨W,w⟩ := reached v hv
      obtain ⟨A,B,ha,hb,he⟩ := w.near.edits
      refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),fun _ => ⟨W,w,?_⟩⟩
      intro i hi j
      exact ⟨he i j (Or.inl (fun h => hi (mem_union_left _ h))),
        he j i (Or.inr (fun h => hi (mem_union_right _ h)))⟩
    · exact ⟨∅,by simp,fun h => (hv h).elim⟩
  choose Z hz using ex
  refine ⟨univ.biUnion Z,?_,?_⟩
  · calc
      _ ≤ ∑ v, (Z v).card := card_biUnion_le
      _ ≤ ∑ _v : I, 2 * r := sum_le_sum fun v _ => (hz v).1
      _ = _ := by simp
  · intro v hv
    obtain ⟨W,w,he⟩ := (hz v).2 hv
    exact ⟨W,w,fun i hi => he i fun h => hi (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)⟩

/-- When enlargement fails, the only rows that can still be missing apart
from the common exceptional set are outgoing rows. Every reverse arc has its
tail in that same exceptional set (frozen arcs included). -/
theorem initial [Fintype I] (S : I → Prop) (reached : ∀ v, S v → d.Reach Q p r v)
    (closed : ∀ v, d.Reach Q p (r + 1) v → S v) :
    ∃ B : Finset V, d.frozen ⊆ B ∧ B.card ≤ d.frozen.card + Fintype.card I * (2 * r) ∧
      (∀ i j, Q i j → ¬ S (d.child.row i) → S (d.child.col j) → i ∈ B) ∧
      (∀ i, i ∉ B → S (d.child.row i) → ¬ d.Ready Q p (r + 1) i →
        ∃ j, Q i j ∧ ¬ S (d.child.col j)) := by
  obtain ⟨Z,hz,chooseW⟩ := child_witnesses S reached
  refine ⟨d.frozen ∪ Z,subset_union_left,(card_union_le _ _).trans (Nat.add_le_add_left hz _),?_,?_⟩
  · intro a b e ha hb
    by_contra hn
    simp only [mem_union,not_or] at hn
    obtain ⟨W,w,eq⟩ := chooseW _ hb
    have he := (eq a hn.2 b).1.mpr e
    exact ha (closed _ ⟨_,(w.delete he hn.1 rfl).1⟩)
  · intro a ha sa miss
    simp only [mem_union,not_or] at ha
    by_cases free : EndRow Q a
    · obtain ⟨W,w,eq⟩ := chooseW _ sa
      exact (miss ⟨W,w.mono (Nat.le_succ _),fun b e => free b ((eq a ha.2 b).1.mp e),
        fun iso b e => iso.2 b ((eq a ha.2 b).2.mp e)⟩).elim
    simp only [EndRow,not_forall,not_not] at free
    obtain ⟨b,e⟩ := free
    refine ⟨b,e,?_⟩
    intro sb
    obtain ⟨W,w,eq⟩ := chooseW _ sb
    obtain ⟨w',ends⟩ := w.delete ((eq a ha.2 b).1.mpr e) ha.1 rfl
    exact miss ⟨_,w',ends,fun iso => (iso.1 _ e).elim⟩

end DenseHC.Factor.Phase
