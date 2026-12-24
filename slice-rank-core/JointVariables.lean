module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical KaehlerDifferential

variable (k : Type*) [Field k] {X Y : Type*}

/-- The common rational function field for the two generic contractions. -/
abbrev JointField (k X Y : Type*) [Field k] := FractionRing (MvPolynomial (X ⊕ Y) k)

def jointX (i : X) : JointField k X Y :=
  algebraMap (MvPolynomial (X ⊕ Y) k) _ (MvPolynomial.X (Sum.inl i))

def jointY (j : Y) : JointField k X Y :=
  algebraMap (MvPolynomial (X ⊕ Y) k) _ (MvPolynomial.X (Sum.inr j))

/-- Localization commutes with Kähler differentials, so a derivation with
values in the fraction field extends across every denominator. -/
private theorem extend_to_fraction {R F : Type*} [CommRing R] [Field F]
    [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (d : Derivation k R F) :
    ∃ δ : Derivation k F F, ∀ p : R, δ (algebraMap R F p) = d p := by
  have : Algebra.FormallyEtale R F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let L := d.liftKaehlerDifferential.liftBaseChange F
  let e := tensorKaehlerEquivOfFormallyEtale k R F
  refine ⟨(L.comp e.symm.toLinearMap).compDer (D k F), fun p => ?_⟩
  change L (e.symm (D k F (algebraMap R F p))) = d p
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]

-- Use the same integer algebra as the abstract field in the kernel estimates,
-- rather than the induced integer algebra of the localization.
attribute [local instance 2000] Ring.toIntAlgebra

/-- Prescribe both sets of derivatives independently while fixing the base
field. Neither finiteness of the index types nor characteristic zero is needed. -/
theorem exists_joint_derivation (dx : X → JointField k X Y) (dy : Y → JointField k X Y) :
    ∃ δ : Derivation ℤ (JointField k X Y) (JointField k X Y),
      (∀ i, δ (jointX k i) = dx i) ∧ (∀ j, δ (jointY k j) = dy j) ∧
      ∀ c : k, δ (algebraMap k (JointField k X Y) c) = 0 := by
  obtain ⟨δ, hδ⟩ := extend_to_fraction k (MvPolynomial.mkDerivation k (Sum.elim dx dy))
  refine ⟨δ.restrictScalars ℤ, ?_, ?_, δ.map_algebraMap⟩
  · intro i
    exact (hδ _).trans (MvPolynomial.mkDerivation_X k _ (Sum.inl i))
  · intro j
    exact (hδ _).trans (MvPolynomial.mkDerivation_X k _ (Sum.inr j))

/-- Differentiate one row variable, holding the entire column fixed. -/
theorem exists_partialX (i : X) :
    ∃ δ : Derivation ℤ (JointField k X Y) (JointField k X Y),
      (∀ t, δ (jointX k t) = if i = t then 1 else 0) ∧ (∀ j, δ (jointY k j) = 0) ∧
      ∀ c : k, δ (algebraMap k (JointField k X Y) c) = 0 :=
  exists_joint_derivation k (fun t => if i = t then 1 else 0) (fun _ => 0)

/-- Differentiate one column variable, holding the entire row fixed. -/
theorem exists_partialY (j : Y) :
    ∃ δ : Derivation ℤ (JointField k X Y) (JointField k X Y),
      (∀ t, δ (jointY k t) = if j = t then 1 else 0) ∧ (∀ i, δ (jointX k i) = 0) ∧
      ∀ c : k, δ (algebraMap k (JointField k X Y) c) = 0 := by
  obtain ⟨δ, hx, hy, hc⟩ := exists_joint_derivation (X := X) k (fun _ => 0)
    (fun t => if j = t then 1 else 0)
  exact ⟨δ, hy, hx, hc⟩

#check exists_joint_derivation
#print axioms exists_joint_derivation

#check exists_partialX
#print axioms exists_partialX
#check exists_partialY
#print axioms exists_partialY

end SliceCore.Block.JointKernel
