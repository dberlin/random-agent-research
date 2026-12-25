module

public import SpliceModel
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Image

@[expose] public section
namespace AdaptiveMCSP
open Finset

abbrev Wire (D : Type) := D → Bool
abbrev Bank (D : Type) := Set (Wire D)
variable {D I : Type}

/-- A single paid operation, with no free negation. -/
inductive Step (S : Bank D) : Wire D → Prop where
  | conj {a b : Wire D} : a ∈ S → b ∈ S → Step S (fun x => a x && b x)
  | disj {a b : Wire D} : a ∈ S → b ∈ S → Step S (fun x => a x || b x)
  | neg {a : Wire D} : a ∈ S → Step S (fun x => !(a x))

/-- A straight-line computation from a set of available truth tables.
Every operation adds just one wire; previously computed wires remain available. -/
inductive Builds (S : Bank D) : ℕ → Bank D → Prop where
  | start : Builds S 0 S
  | add {n : ℕ} {T : Bank D} {f : Wire D} : Builds S n T → Step T f → Builds S (n+1) (insert f T)

variable {S T U : Bank D} {a : Wire D} {n m : ℕ}

theorem Builds.sub (h : Builds S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | add _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Builds.append (h : Builds S n T) (k : Builds T m U) : Builds S (n+m) U := by
  induction k with
  | start => exact h
  | add _ step ih => exact .add ih step

/-- A reusable upper bound, stable under extra wires in the initial bank. -/
def Cost (S : Bank D) (n : ℕ) (T : Bank D) : Prop :=
  ∀ U : Bank D, S ⊆ U → ∃ m ≤ n, ∃ V, Builds U m V ∧ T ⊆ V

theorem Cost.free (h : T ⊆ S) : Cost S n T :=
  fun U hu => ⟨0, Nat.zero_le _, U, .start, h.trans hu⟩

theorem Cost.mono {R : Bank D} (h : Cost S n T) (hs : S ⊆ U) (hn : n ≤ m) (ht : R ⊆ T) :
    Cost U m R := by
  intro W hw
  obtain ⟨k,hk,V,hv,tv⟩ := h W (hs.trans hw)
  exact ⟨k,hk.trans hn,V,hv,ht.trans tv⟩

theorem Cost.keep (h : Cost S n T) : Cost S n (S ∪ T) := by
  intro W hw
  obtain ⟨k,hk,V,hv,tv⟩ := h W hw
  exact ⟨k,hk,V,hv,Set.union_subset (hw.trans hv.sub) tv⟩

theorem Cost.trans (h : Cost S n T) (k : Cost T m U) : Cost S (n+m) U := by
  intro W hw
  obtain ⟨j,hj,V,hv,tv⟩ := h W hw
  obtain ⟨l,hl,Z,hz,uz⟩ := k V tv
  exact ⟨j+l,Nat.add_le_add hj hl,Z,hv.append hz,uz⟩

theorem Cost.join (h : Cost S n T) (k : Cost S m U) : Cost S (n+m) (T ∪ U) := by
  apply h.keep.trans
  exact ((k.mono Set.subset_union_left le_rfl Set.Subset.rfl).keep).mono Set.Subset.rfl le_rfl
    (Set.union_subset_union Set.subset_union_right Set.Subset.rfl)

theorem Step.cost (h : Step S a) : Cost S 1 {a} := by
  intro W hw
  have step : Step W a := by
    cases h with
    | conj x y => exact .conj (hw x) (hw y)
    | disj x y => exact .disj (hw x) (hw y)
    | neg x => exact .neg (hw x)
  exact ⟨1,le_rfl,_,.add .start step,Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem Cost.each (s : Finset I) (f : I → Wire D) (h : ∀ i ∈ s, Cost S n {f i}) :
    Cost S (s.card * n) (f '' (s : Set I)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .free (by simp)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul, coe_insert, Set.image_insert_eq]
    have a := ih fun j hj => h j (mem_insert_of_mem hj)
    exact (a.join (h i (mem_insert_self _ _))).mono Set.Subset.rfl le_rfl (by simp)

theorem Cost.all [Fintype I] (f : I → Wire D) (h : ∀ i, Cost S n {f i}) :
    Cost S (Fintype.card I * n) (Set.range f) := by
  simpa using Cost.each univ f (fun i _ => h i)

#check Cost.all
#print axioms Cost.all
#print axioms Step.cost
end AdaptiveMCSP
