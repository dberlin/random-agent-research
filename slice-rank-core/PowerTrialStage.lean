module

public import PowerTrialExistence

/-! Fresh trial selection. A zero maximum also admits a trial: the cap
is zero and the pivot price vanishes. No persistence assumption or
change in the first-avoiding assignment is necessary. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset ListPack

private theorem reference_subset {I J L : Type} [Fintype I] [Fintype J]
    {X : I → Type} {Y : J → Type} (H : SimpleGraph I) (C : I → J → Prop)
    (a : ∀ i, X i → L) (b : ∀ j, Y j → L) (D S : ∀ i, Finset (X i))
    (Q : Finset (∀ j, Y j)) (i : I) : reference H C a b D S Q i ⊆ D i := by
  intro x hx
  exact (mem_filter.mp hx).1

variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
  (T : (∀ j, Y j) → (∀ i, X i) → F) (c : I → K)
  (s E h ε : ℝ) (cap : ℝ → ℕ)

def surviving (a : ∀ i, X i → L) (B : Finset L) (i : I) :=
  univ.filter fun x => a i x ∉ B

abbrev Stage (B : Finset L) :=
  TrialData H G C a b T c s E h ε (surviving a B)
    (cap (trialMaximum H G C a b T s (weight E) (surviving a B)))

namespace Stage
variable {H G C a b T c s E h ε cap}
  (draw : ∀ B, Stage H G C a b T c s E h ε cap B)

def use (B : Finset L) := (draw B).used

theorem fresh (B : Finset L) : Disjoint (use draw B).active B := by
  let t := draw B
  have one (U : ∀ i, Finset (X i)) (sub : ∀ i, U i ⊆ surviving a B i) :
      Disjoint (activeLabels a U) B := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact (mem_filter.mp (sub i hx)).2
  exact disjoint_union_left.mpr ⟨one t.S t.ok.inside,
    one _ fun i => Subset.trans (flatten_sub t.plan.piv i)
      (reference_subset H C a b _ t.S t.Q i)⟩

abbrev Index (J : Type) [Fintype J] := Fin (Fintype.card J+1)
def before (i : Index J) := trial (use draw) id i

def finalMask := past (use draw) id (Fintype.card J+1)

abbrev finalSide := surviving a (finalMask draw)

theorem sub (i : Index J) (k : I) : finalSide draw k ⊆ surviving a (before draw i) k := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun bad => (mem_filter.mp hx).2 ?_⟩
  exact past_mono (use draw) id (Nat.le_of_lt i.isLt) bad

theorem gone (i : Index J) (k : I) (x : X k) (hx : x ∈ finalSide draw k) :
    a k x ∉ (draw (before draw i)).used.all :=
  fun bad => (mem_filter.mp hx).2 (trial_removed (use draw) id i bad)

def assign (r : ∀ j, Y j) := first (use draw) id b (fresh draw) r

theorem avoids (r : ∀ j, Y j) :
    Disjoint (draw (before draw (assign draw r))).used.active (tupleLabels b r) :=
  first_avoids (use draw) id b (fresh draw) r

def residual (r : ∀ j, Y j) :=
  (draw (before draw (assign draw r))).output (sub draw (assign draw r)) (gone draw (assign draw r)) r

#print axioms fresh
#print axioms sub
#print axioms gone
#print axioms avoids
end Stage
end SliceCore.TensorTransport.Power.Passive
