module

public import JointTable
public import Generated

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t H : ℕ} {V K : Type} [Field K]

abbrev Row (I : Finset (Fin m)) (V : Type) := Low (fun _ : Fin m => V) I
abbrev Col (I : Finset (Fin m)) (V : Type) := Outside (fun _ : Fin m => V) I

def combine (I : Finset (Fin m)) (x : Row I V) (z : Col I V) : Fin m → V :=
  stitch (X:=fun _ => V) I x z

/-- A local generator is fixed only on low axes. -/
def Local (I D : Finset (Fin m)) : Prop := ∀ a ∉ I, a ∈ D

def key (I D : Finset (Fin m)) (b : V) (x : Row I V) : Row I V :=
  fun a => if a.val ∈ D then x a else b

def column (I D : Finset (Fin m)) (b : V) (g : Table (Fin m) V K) (x r : Row I V) : K :=
  if Local I D ∧ key I D b x = r then g (combine I x (fun _ => b)) else 0

/-- An embedded initial cube with one independent letter per outside axis. -/
structure Initial (idx : Fin m → V → ℕ) (I : Finset (Fin m)) (H : ℕ) where
  h : ℕ
  place : (Fin (h+1) → Fin H) → Col I V
  injective : Function.Injective place
  small : ∀ y (a : {a // a ∉ I}), idx a (place y a) ≤ H
  vary : ∀ a : {a // a ∉ I}, ∃ i : Fin (h+1), ∀ y v a', a' ≠ a →
    place (Function.update y i v) a' = place y a'

/-- Fully fixed tensors can participate in interpolation without having to
be annihilated: they are never local to a proper set of axes. -/
def KillsProper (G : System (univ : Finset (Fin m)) V K t) [Fintype V]
    (f : Table (Fin m) V K) : Prop :=
  ∀ j, (G.D j).Nonempty → ∀ u : Table (Fin m) V K, On (G.D j) u →
    (∑ x, f x * (G.g j * u) x) = 0

end SliceCore.Block.Joint
