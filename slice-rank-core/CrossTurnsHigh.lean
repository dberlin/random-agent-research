module
public import CrossLift
public import CrossRotate
public import BandGeometryPrice
public import ProbeCount

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Module Block Block.TensorBasis
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p q : ℕ}
  {S U : Submodule K (Grid m n p → K)}

def High (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (e : Grid A.size B.size C.size ≃ I) : Prop :=
  ∀ L : Grid A.size B.size C.size → K,
    (∀ t, L t ≠ 0 → t ∈ Leads e (U.map (tripleMap A.out B.out C.out))) →
    (∀ v ∈ S, (∑ t, L t * tripleMap A.out B.out C.out v t) = 0) →
    ∀ i, L i ≠ 0 → i.1.val ≤ i.2.2.val → i.2.1.val ≤ i.2.2.val →
    ∀ X Y Z : ℕ, X ≤ finrank K H.X + (i.1.val+1) → Y ≤ finrank K H.Y + (i.2.1.val+1) →
    Z ≤ finrank K H.Z + (i.2.2.val+1) →
    probeEnvelope 4 q X Y Z ∧
    Band.Geometry.required 4 q (finrank K H.X + finrank K H.Y + finrank K H.Z)
      (Band.Geometry.pair (finrank K H.X) (finrank K H.Y) (finrank K H.Z)) X Y Z

def All (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (e : Grid A.size B.size C.size ≃ I) : Prop :=
  ∀ L : Grid A.size B.size C.size → K,
    (∀ t, L t ≠ 0 → t ∈ Leads e (U.map (tripleMap A.out B.out C.out))) →
    (∀ v ∈ S, (∑ t, L t * tripleMap A.out B.out C.out v t) = 0) →
    ∀ i, L i ≠ 0 → ∀ X Y Z : ℕ,
    X ≤ finrank K H.X + (i.1.val+1) → Y ≤ finrank K H.Y + (i.2.1.val+1) →
    Z ≤ finrank K H.Z + (i.2.2.val+1) →
    probeEnvelope 4 q X Y Z ∧
    Band.Geometry.required 4 q (finrank K H.X + finrank K H.Y + finrank K H.Z)
      (Band.Geometry.pair (finrank K H.X) (finrank K H.Y) (finrank K H.Z)) X Y Z

#check High
#print axioms High
#check All
#print axioms All
end SliceCore.Corner.Cross
