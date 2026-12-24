module

public import Model
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
namespace SliceCore.Rect
open Classical

variable {I F : Type} {V : I → Type} [Field F]

structure Decomp (T : (∀ i, V i) → F) (k : ℕ) where
  slot : Fin k → I
  factor : ∀ j, V (slot j) → F
  rest : Fin k → (∀ i, V i) → F
  away : ∀ j x y, (∀ i, i ≠ slot j → x i = y i) → rest j x = rest j y
  eq_sum : ∀ x, T x = ∑ j, factor j (x (slot j)) * rest j x

def HasRank (T : (∀ i, V i) → F) (k : ℕ) : Prop :=
  Nonempty (Decomp T k) ∧ ∀ l, Nonempty (Decomp T l) → k ≤ l

def common (T : (∀ i, V i) → F) (k : ℕ) (i : I) : Submodule F (V i → F) :=
  Submodule.span F {f | ∃ (D : Decomp T k) (j : Fin k) (h : D.slot j = i),
    (h ▸ D.factor j : V i → F) = f}

variable {T : (∀ i, V i) → F} {k b : ℕ}

/-- Each slot reads its own coordinate of the common product alphabet. -/
private def pad (T : (∀ i, V i) → F) (x : I → ∀ i, V i) : F := T (fun i => x i i)

private def extend (D : Decomp T k) : SliceCore.Decomp (pad T) k where
  slot := D.slot
  factor j w := D.factor j (w (D.slot j))
  rest j x := D.rest j (fun i => x i i)
  away j _ _ h := D.away j _ _ fun i hi => congrFun (h i hi) i
  eq_sum x := D.eq_sum (fun i => x i i)

variable [∀ i, Nonempty (V i)]

private def embed (i : I) (v : V i) : ∀ j, V j :=
  Function.update (fun j => Classical.arbitrary (V j)) i v

private def restrict (D : SliceCore.Decomp (pad T) k) : Decomp T k where
  slot := D.slot
  factor j v := D.factor j (embed (D.slot j) v)
  rest j x := D.rest j (fun i => embed i (x i))
  away j _ _ h := D.away j _ _ fun i hi => congrArg (embed i) (h i hi)
  eq_sum x := by
    simpa only [pad, embed, Function.update_self] using D.eq_sum (fun i => embed i (x i))

/-- A uniform bound on common factors over every finite alphabet also holds
for a table whose slots have different nonempty finite alphabets. -/
theorem common_bound [Fintype I] [∀ i, Fintype (V i)] (s : I)
    (bound : ∀ (W : Type) [Fintype W] (U : (I → W) → F), SliceCore.HasRank U k →
      Module.finrank F (SliceCore.common U k s) ≤ b)
    (hT : HasRank T k) : Module.finrank F (common T k s) ≤ b := by
  have hpad : SliceCore.HasRank (pad T) k :=
    ⟨hT.1.map extend, fun l h => hT.2 l (h.map restrict)⟩
  let L := LinearMap.funLeft F F (embed (V := V) s)
  have sub : common T k s ≤ (SliceCore.common (pad T) k s).map L := by
    apply Submodule.span_le.mpr
    rintro f ⟨D, j, rfl, rfl⟩
    refine ⟨(extend D).factor j, Submodule.subset_span ⟨extend D, j, rfl, rfl⟩, ?_⟩
    funext v
    simp only [L, LinearMap.funLeft_apply, extend, embed, Function.update_self]
  exact (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le L _).trans (bound _ _ hpad))

#print axioms common_bound
end SliceCore.Rect
