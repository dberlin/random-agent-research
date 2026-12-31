module

public import Synthesis

@[expose] public section
noncomputable section
namespace Multi.LabelPrice
open Finset
open scoped Classical
variable {V D : Type} {S : V → Finset D} {v w : V} {q : Table D}

/-- The two properties of the grid used in the private parent argument. -/
structure Shared (S : V → Finset D) : Prop where
  separate : ∀ v u w, S v ⊆ S u ∪ S w → u = v ∨ w = v
  nonempty : ∀ v, (S v).Nonempty
  twice : ∀ v i, i ∈ S v → ∃ w, w ≠ v ∧ i ∈ S w

def forces (S : V → Finset D) (v : V) (q : Table D) := ∀ b r, S v ⊆ r → q b r

/-- AND, OR and NOT parents can be distinguished by their behavior on
    minimal label rows, upward cones and the all-zero row. -/
def Mark (S : V → Finset D) (v : V) (q : Table D) :=
  (forces S v q ∧ ∀ u, forces S u q → u = v) ∨
  (q false (S v) ∧ (∀ u, q false (S u) → u = v) ∧ ¬q false ∅) ∨ q = neg (mono (S v))

lemma Shared.identify (h : Shared S) (e : S v ⊆ S w) : w = v :=
  (h.separate v w w (e.trans subset_union_left)).elim id id

lemma Shared.empty (h : Shared S) (v : V) : ¬ S v ⊆ ∅ := by
  obtain ⟨i,hi⟩ := h.nonempty v
  exact fun e => notMem_empty _ (e hi)

lemma Shared.label (h : Shared S) (v : V) : Mark S v (mono (S v)) :=
  .inl ⟨fun _ _ e => e,fun _ e => h.identify (e false _ Subset.rfl)⟩

lemma Mark.unique (h : Shared S) (a : Mark S v q) (b : Mark S w q) : v = w := by
  rcases a with ⟨p,u⟩ | ⟨p,u,n⟩ | rfl
  · rcases b with ⟨r,_⟩ | ⟨_,r,_⟩ | e
    · exact (u w r).symm
    · exact r v (p false _ Subset.rfl)
    · rw [e] at p
      exact (p false (S v ∪ S w) subset_union_left subset_union_right).elim
  · rcases b with ⟨r,_⟩ | ⟨_,r,_⟩ | e
    · exact (u w (r false _ Subset.rfl)).symm
    · exact r v p
    · rw [e] at n
      exact (n (h.empty w)).elim
  · rcases b with ⟨r,_⟩ | ⟨_,_,n⟩ | e
    · exact (r false (S v ∪ S w) subset_union_right subset_union_left).elim
    · exact (n (h.empty v)).elim
    · apply h.identify (v:=w) (w:=v)
      by_contra bad
      have miss : neg (mono (S w)) false (S v) := bad
      rw [← e] at miss
      exact miss Subset.rfl

lemma Mark.paid (h : Shared S) (a : Mark S v q) : ¬Free q := by
  rcases a with ⟨p,u⟩ | ⟨p,u,_⟩ | rfl
  · rintro (rfl | ⟨i,rfl⟩)
    · exact Bool.false_ne_true (p false _ Subset.rfl)
    obtain ⟨w,n,hw⟩ := h.twice v i (singleton_subset_iff.mp (p false _ Subset.rfl))
    exact n (u w fun _ _ e => singleton_subset_iff.mpr (e hw))
  · rintro (rfl | ⟨i,rfl⟩)
    · exact Bool.false_ne_true p
    obtain ⟨w,n,hw⟩ := h.twice v i (singleton_subset_iff.mp p)
    exact n (u w (singleton_subset_iff.mpr hw))
  · have p : neg (mono (S v)) false ∅ := h.empty v
    rintro (e | ⟨i,e⟩) <;> rw [e] at p
    · exact Bool.false_ne_true p
    · exact notMem_empty i (singleton_subset_iff.mp p)

end Multi.LabelPrice
