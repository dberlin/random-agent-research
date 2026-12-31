module

public import FalseTree

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.FalseSide
open Finset
open scoped Classical
variable {I : Type} {f : Cube I → Prop} {w : ℕ}

/-- A positive certificate of width at most `w` exists on every true input. -/
def Width (f : Cube I → Prop) (w : ℕ) :=
  ∀ x, f x → ∃ s : Finset I, s.card ≤ w ∧ (∀ i ∈ s, x i = true) ∧
    ∀ y : Cube I, (∀ i ∈ s, y i = true) → f y

variable [Fintype I]

def zeros (z : Cube I) := univ.filter fun i => z i = false

lemma extend {x : Cube I} (h : ¬ f x) : ∃ z, x ≤ z ∧ Maximal (fun y => ¬ f y) z :=
  (Set.toFinite {y | ¬ f y}).exists_le_maximal (a:=x) h

/-- Enlarging the query set removes a previously unqueried zero from
    every maximal false point above some input still consistent with R. -/
private lemma drop {R : Cube I → Prop} {u s : Finset I} {y z : Cube I}
    (fixed : ∀ a b, R a → R b → ∀ i ∈ u, a i = b i) (hy : R y)
    (ones : ∀ i ∈ s, y i = true) (cert : ∀ a : Cube I, (∀ i ∈ s, a i = true) → f a)
    (hz : ¬f z) (above : ∃ x, R x ∧ x ≤ z) :
    (zeros z \ (u ∪ s)).card < (zeros z \ u).card := by
  obtain ⟨x,hx,e⟩ := above
  apply card_lt_card
  refine ⟨sdiff_subset_sdiff (Subset.refl _) subset_union_left,fun sub => hz (cert z ?_)⟩
  intro i hi
  by_cases k : i ∈ u
  · have t := e i
    rw [fixed x y hx hy i k,ones i hi] at t
    exact le_antisymm le_top t
  cases h : z i with
  | true => rfl
  | false =>
    have n := sub (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i,h⟩,k⟩)
    exact ((mem_sdiff.mp n).2 (mem_union_right _ hi)).elim

private lemma rounds (width : Width f w) (r : ℕ) (R : Cube I → Prop) (u : Finset I)
    (fixed : ∀ a b, R a → R b → ∀ i ∈ u, a i = b i)
    (bound : ∀ z, Maximal (fun y => ¬ f y) z → (∃ x, R x ∧ x ≤ z) →
      (zeros z \ u).card ≤ r) : Tree f R (r*w) := by
  induction r generalizing R u with
  | zero =>
    by_cases hit : ∃ y, R y ∧ f y
    · obtain ⟨y,hy,e⟩ := hit
      obtain ⟨s,_,ones,cert⟩ := width y e
      refine .stop true fun x hx => ⟨fun _ => rfl,fun _ => ?_⟩
      by_contra no
      obtain ⟨z,le,hz⟩ := extend no
      have a : ∃ a, R a ∧ a ≤ z := ⟨x,hx,le⟩
      exact Nat.not_lt_zero _ ((drop fixed hy ones cert hz.1 a).trans_le (bound z hz a))
    · exact .stop false fun x hx => ⟨fun e => (hit ⟨x,hx,e⟩).elim,by simp⟩
  | succ r ih =>
    by_cases hit : ∃ y, R y ∧ f y
    · obtain ⟨y,hy,e⟩ := hit
      obtain ⟨s,small,ones,cert⟩ := width y e
      rw [Nat.succ_mul]
      refine (Tree.batch (R:=R) (d:=r*w) s ?_).widen (fun _ h => h) (Nat.add_le_add_left small _)
      intro v
      refine ih _ (u ∪ s) ?_ ?_
      · rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩ i hi
        rcases mem_union.mp hi with h|h
        · exact fixed a b ha hb i h
        · exact (sa i h).trans (sb i h).symm
      · rintro z hz ⟨x,⟨hx,_⟩,le⟩
        have a : ∃ a, R a ∧ a ≤ z := ⟨x,hx,le⟩
        exact Nat.le_of_lt_succ ((drop fixed hy ones cert hz.1 a).trans_le (bound z hz a))
    · exact .stop false fun x hx => ⟨fun e => (hit ⟨x,hx,e⟩).elim,by simp⟩

/-- The maximal-false-input bound on deterministic decision-tree depth. -/
theorem deterministic (width : Width f w) (r : ℕ)
    (bound : ∀ z, Maximal (fun y => ¬ f y) z → (zeros z).card ≤ r) :
    Tree f (fun _ => True) (r*w) := by
  refine rounds width r _ ∅ (by simp) fun z hz _ => ?_
  simpa only [sdiff_empty] using bound z hz

end PartialComposition.Pattern.FalseSide
