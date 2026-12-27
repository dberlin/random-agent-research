module

public import PachCube
public import PachRay
public import PachAffine
public import PachOptimizer
public import PachPolar
public import PachShear
public import PachShift
public import PachFiber
public import PachGrouped
public import PachMajorization
public import PachSlope
public import PachIteration
public import PachBasis
public import PachWeakRows
public import PachRate
public import PachConstant
public import PachUpper
public import PachSharp
public import PachBorel
public import PachSurplus
public import PachProject
public import PachForcedRows
public import PachOrderedGram
public import PachHistory
public import PachGramVolume
public import PachRadii
public import PachNarrowDimension
public import PachNarrowGain
public import PachSimultaneous
public import PachForcing
public import PachRetained
public import PachSteiner
public import PachInradius
public import PachChen
public import PachLift
public import PachCompletion
public import PachBrunn
public import PachSection
public import PachConvolution
public import PachMean
public import PachCentered
public import PachGain
public import PachDefect
public import PachThreshold
public import PachClip
public import PachComparison
public import PachTopGram
public import PachDeletion
public import PachPrice
public import PachRowsPrice
public import PachTail
public import PachDisk
public import PachVertical
public import PachClosure
public import PachComplexSlice
public import PachAffineSlice
public import PachSigns
public import PachExtraction
public import PachPositive
public import PachRankOne
public import PachData
public import PachDeterminant
public import PachRecovery
public import PachMoments
public import PachPencilStable
public import PachRatio
public import PachFactors

@[expose] public section

namespace PachSelection

open Matrix Finset
open scoped Classical

/-- Apply the union bound to unnormalized determinant weights. -/
theorem exists_good_transversal {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (mass : Ω → ℝ) (bad : ι → Set Ω) (hn : ∀ x, 0 ≤ mass x) (b : ℝ)
    (hbad : ∀ i, (∑ x, if x ∈ bad i then mass x else 0) < b)
    (ht : Fintype.card ι * b ≤ ∑ x, mass x) : ∃ x, ∀ i, x ∉ bad i := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hbad i)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hs
  refine (not_lt_of_ge (ht.trans (sum_le_sum ?_))) hs
  intro x _
  obtain ⟨i, hi⟩ := h x
  exact le_trans (by simp [hi] : mass x ≤ if x ∈ bad i then mass x else 0)
    (single_le_sum (f := fun j => if x ∈ bad j then mass x else 0)
      (fun j _ => by split <;> simp [hn]) (mem_univ i))

/-- The same point works in every original rainbow hull, before scaling. -/
theorem commonPoint_of_replacements {ι κ η τ : Type*} [Fintype ι] [Nonempty ι] [Nonempty τ]
    (p : τ → ι → κ → ℝ) (T : (Option κ → ℝ) ≃ₗ[ℝ] (η → ℝ))
    (D : Matrix ι η ℝ) (hD : LinearIndependent ℝ D.row)
    (h : ∀ t i, ∃ (s : ℝ) (e : ι → ℝ), 0 < s ∧ e i = 0 ∧
      (∀ j, i ≠ j → |e j| ≤ 1 / (2 * (Fintype.card ι : ℝ))) ∧
      s • T (affineLift (p t i)) = D i + e ᵥ* D) :
    ∃ q : κ → ℝ, ∀ t, q ∈ convexHull ℝ (Set.range (p t)) := by
  let R : τ → Matrix ι η ℝ := fun t i => T (affineLift (p t i))
  exact commonConvexHull_of_commonPositiveRay p T (R := R)
    (fun _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩) (commonPositiveRay D hD R h).2

open scoped RealInnerProductSpace

/-- The generated cone and its positive dual admit centered, mutually polar
sections at a common unit axis. No maximizing coefficients are assumed. -/
theorem exists_polar_sections {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Nonempty ι] (v : ι → E) (hv : LinearIndependent ℝ v) :
    ∃ (z : E) (w : ι → E),
      let K := convexHull ℝ (Set.range w)
      let C := PointedCone.hull ℝ (Set.range v)
      ‖z‖ = 1 ∧ AffineIndependent ℝ w ∧ Finset.univ.centroid ℝ w = 0 ∧
        (∀ x ∈ K, ⟪z, x⟫ = 0) ∧ unitSection z C = (fun x => z + x) '' K ∧
        unitSection z (PointedCone.dual (innerₗ E) C) = (fun y => z - y) '' transversePolar z K := by
  obtain ⟨t, z, ht, hz, hbal⟩ := exists_centeredCone v hv
  obtain ⟨hu, hc, ho, hs, hd, ha⟩ := centeredConeSections v t z ht hz hbal
  exact ⟨z, fun j => ((Fintype.card ι : ℝ) * t j) • v j - z, hu, ha hv, hc, ho, hs, hd⟩

end PachSelection
