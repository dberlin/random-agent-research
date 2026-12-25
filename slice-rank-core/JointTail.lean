module

public import JointFlat
public import JointCharge

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} {K : Type} [Field K]

/-- Keep all tuples above the threshold off `I`, not just a single cell. -/
def upperPart (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (I : Finset (Fin m)) (H : ℕ)
    (x : ∀ a, X a) : K := if ∀ a ∉ I, H < idx a (x a) then f x else 0

abbrev Low (X : Fin m → Type) (I : Finset (Fin m)) := ∀ a : {a // a ∈ I}, X a
abbrev Outside (X : Fin m → Type) (I : Finset (Fin m)) := ∀ a : {a // a ∉ I}, X a
abbrev High (idx : ∀ a, X a → ℕ) (I : Finset (Fin m)) (H : ℕ) :=
  {z : Outside X I // ∀ a : {a // a ∉ I}, H < idx a (z a)}

def stitch (I : Finset (Fin m)) (x : Low X I) (z : Outside X I) : ∀ a, X a :=
  (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) X).symm (x,z)

def upperMatrix (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (I : Finset (Fin m)) (H : ℕ) :
    Matrix (Low X I) (High idx I H) K := Matrix.of fun x z => f (stitch I x z.val)

/-- The two parts of the low tuple really are disjoint sets of axes. -/
def Physical {I : Finset (Fin m)} {Y : Type} (C : Crossing K (Low X I) Y)
    (S : Finset (Fin m)) : Prop := S ⊆ I ∧
  ∀ r s r' s' (a : {a // a ∈ I}),
    C.join (r,s) a = if a.val ∈ S then C.join (r',s) a else C.join (r,s') a

end SliceCore.Block.Joint
