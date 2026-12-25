module
public import BandDetectBasis

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Module Block Block.TensorBasis
variable {K : Type} [Field K] {m n p : ℕ}

/-- Entry ranks are maximal after every further product change, including
singular changes. The row list may have repeats and need not be ordered. -/
def Best (U : Submodule K (Grid m n p → K)) : Prop :=
  ∀ (D : Type) [Fintype D] (f : D → Grid m n p)
    (A : Module.End K (Fin m → K)) (B : Module.End K (Fin n → K)) (C : Module.End K (Fin p → K)),
    finrank K (U.map ((LinearMap.funLeft K K f).comp (tripleMap A B C))) ≤
      finrank K (U.map (LinearMap.funLeft K K f))

def rotate : (Grid m n p → K) →ₗ[K] (Grid n p m → K) :=
  LinearMap.funLeft K K (fun t => (t.2.2,t.1,t.2.1))

/-- Read a pivot by an arbitrary linear ordering of the quotient grid. -/
def Leads {I : Type} [Fintype I] [LinearOrder I] (e : Grid m n p ≃ I)
    (U : Submodule K (Grid m n p → K)) : Set (Grid m n p) :=
  {i | e i ∈ probePivots (fun j => LinearMap.proj (e.symm j)) U}

end SliceCore.Corner.Cross
