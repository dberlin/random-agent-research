module

public import JointHighRank
public import JointHighCross

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {idx : ∀ a, X a → ℕ} {f : (∀ a, X a) → K} {I : Finset (Fin m)} {H q : ℕ}

/-- Local evidence on an initial test cube. Only low positions occurring in
nonexceptional upper slices have to be interpolated. The high settings of a
crossing term omit a coordinate, and its free low factors use actual axes. -/
structure SliceTests (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K)
    (I : Finset (Fin m)) (H q : ℕ) where
  h : ℕ
  L : Type
  G : Type
  [finL : Fintype L]
  [finG : Fintype G]
  A : Matrix (Low X I) L K
  -- Every upper index is strictly above H, so the prefix includes H+1.
  C : G → Crossing K (Low X I) (Fin (h+1) → Fin (H+1))
  bad : Set (High idx I H)
  single : bad.Subsingleton
  interp : ∀ t : (Fin (h+1) → Fin (H+1)) → Low X I → K, ∃ d b,
    ∀ y x, (∃ z ∉ bad, upperMatrix idx f I H x z ≠ 0) → generated A C d b y x = t y x
  annihilate : ∀ (l : L) (d : High idx I H → K),
    (∑ z, ∑ x, upperMatrix idx f I H x z * (A x l * d z)) = 0
  cross : ∀ g, ∃ i : Fin (h+1), ∀ y a, (C g).setting (Function.update y i a) = (C g).setting y
  count : Fintype.card G ≤ q
  axes : ∀ g, ∃ S, Physical (C g) S

attribute [instance] SliceTests.finL SliceTests.finG

/-- Charge only the omitted columns, allowing zero loss when none are omitted. -/
theorem SliceTests.charge_loss (tests : SliceTests idx f I H q) (pos : 0 < H)
    {loss : ℕ} (boundLoss : Fintype.card ↥tests.bad ≤ loss) {U : ℕ}
    (bound : ∀ S ⊆ I, (fullCut (upperPart idx f I H) S).rank ≤ U) :
    H * ((fullCut (upperPart idx f I H) I).rank - loss) ≤ q * U := by
  rw [← upper_rank]
  refine (Nat.mul_le_mul_right _ (Nat.le_succ H)).trans ?_
  refine cube_charge (pos.trans (Nat.lt_succ_self H)) _ tests.A tests.C tests.bad boundLoss tests.interp
    tests.annihilate tests.cross tests.count ?_
  intro g
  obtain ⟨S,hs⟩ := tests.axes g
  exact (hs.joint_le idx f H).trans (bound S hs.1)

/-- The rank loss is for one omitted column only. The maximum on the right
prices the entire table, including this column, at every free low cut. -/
theorem SliceTests.charge (tests : SliceTests idx f I H q) (pos : 0 < H) {U : ℕ}
    (bound : ∀ S ⊆ I, (fullCut (upperPart idx f I H) S).rank ≤ U) :
    H * ((fullCut (upperPart idx f I H) I).rank - 1) ≤ q * U := by
  refine tests.charge_loss pos (Fintype.card_le_one_iff_subsingleton.mpr ?_) bound
  exact ⟨fun i j => Subtype.ext (tests.single i.property j.property)⟩

#check SliceTests.charge_loss
#print axioms SliceTests.charge_loss
#check SliceTests.charge
#print axioms SliceTests.charge
end SliceCore.Block.Joint
