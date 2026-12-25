module

public import Amalgam
public import JointLow
public import SlackGeneric
public import SlackWidths

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule JointKernel

namespace JointKernel
variable {F K X Y I : Type} [Field F] [Field K] {s t : ℕ}

/-- Only the values of the two maps on the listed generators have to agree.
In particular the lists need not be bases of their spans. -/
theorem finrank_map_span_extension {V W Z : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module K W] [Fintype I] [Fintype Z]
    (f : F →+* K) (g : I → V) (h : I → W)
    (L : V →ₗ[F] (Z → F)) (N : W →ₗ[K] (Z → K))
    (agree : ∀ i z, N (h i) z = f (L (g i) z)) :
    finrank K ((span K (Set.range h)).map N) = finrank F ((span F (Set.range g)).map L) := by
  rw [map_span, ← Set.range_comp, map_span, ← Set.range_comp]
  have eq := Paired.rank_extension f (Matrix.of fun z i => L (g i) z)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at eq
  rw [show N ∘ h = fun i z => f (L (g i) z) from funext fun i => funext (agree i)]
  exact eq

private def outputs (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
    (X → Y → F) →ₗ[F] ((Fin s × Y) ⊕ (Fin t × X) → F) :=
  LinearMap.pi (Sum.elim
    (fun p => (LinearMap.proj p.2).comp (rowOutput (r p.1)))
    (fun p => (LinearMap.proj p.2).comp (colOutput (c p.1))))

private theorem extend_dual [Fintype X] (f : F →+* K) (r : Dual F (X → F)) :
    ∃ R : Dual K (X → K), ∀ v : X → F, R (fun x => f (v x)) = f (r v) := by
  obtain ⟨w,hw⟩ := coefficients r
  refine ⟨∑ x, f (w x) • LinearMap.proj x, fun v => ?_⟩
  simp [hw, LinearMap.sum_apply]

variable [Fintype X] [Fintype Y]

private theorem detects_rank (W : Submodule F (X → Y → F))
    (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
    Detects W r c ↔ finrank F (W.map (outputs r c)) = finrank F W := by
  constructor
  · intro det
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro M hz
    exact Subtype.ext (det M.val M.property
      (fun i => funext fun y => congrFun hz (.inl (i,y)))
      (fun j => funext fun x => congrFun hz (.inr (j,x))))
  · intro h M hM hr hc
    have inj := LinearMap.disjoint_ker_iff_injOn.mp (disjoint_ker_of_finrank_le _ h.ge)
    apply inj hM W.zero_mem
    rw [map_zero]
    funext p
    cases p with
    | inl a => exact congrFun (hr a.1) a.2
    | inr b => exact congrFun (hc b.1) b.2

/-- The extended lists detect *all* combinations over `K`, not just images
of combinations over `F`. The rank of the readings and the dimension of the
matrix span are preserved separately. -/
theorem HasTests.map_span [Fintype I] {g : I → X → Y → F}
    (det : HasTests (span F (Set.range g)) s t) (f : F →+* K) :
    HasTests (span K (Set.range fun i x y => f (g i x y))) s t := by
  let := f.toAlgebra
  obtain ⟨r,c,d⟩ := det
  choose R hr using fun i => extend_dual f (r i)
  choose C hc using fun j => extend_dual f (c j)
  refine ⟨R,C,(detects_rank _ R C).mpr ?_⟩
  have dim := SlackInterior.finrank_extendMatrices K (span F (Set.range g))
  rw [SlackInterior.extendMatrices_span] at dim
  refine (finrank_map_span_extension f g _ (outputs r c) (outputs R C) ?_).trans
    (((detects_rank _ r c).mp d).trans dim.symm)
  intro i p
  cases p with
  | inl a => exact hr a.1 (fun x => g i x a.2)
  | inr b => exact hc b.1 (g i b.2)

/-- The same transfer for a subspace given without generators. -/
theorem HasTests.extendMatrices [Algebra F K] {W : Submodule F (X → Y → F)}
    (det : HasTests W s t) : HasTests (SlackInterior.extendMatrices K W) s t := by
  have basis : span F (Set.range (W.subtype ∘ finBasis F W)) = W := by
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, range_subtype]
  rw [← basis, SlackInterior.extendMatrices_span]
  exact (basis.symm ▸ det : HasTests (span F (Set.range (W.subtype ∘ finBasis F W))) s t).map_span
    (algebraMap F K)

omit [Fintype X] [Fintype Y] in
theorem HasTests.pad_columns {W : Submodule F (X → Y → F)} {u : ℕ}
    (det : HasTests W s t) (ht : t ≤ u) : HasTests W s u := by
  obtain ⟨r,c,d⟩ := det
  refine ⟨r,fun i => if h : i.val < t then c ⟨i,h⟩ else 0,fun M hm hr hc => d M hm hr ?_⟩
  intro i
  simpa only [Fin.val_castLE, dite_eq_left i.isLt] using hc (Fin.castLE ht i)

#check finrank_map_span_extension
#print axioms finrank_map_span_extension
#check HasTests.map_span
#print axioms HasTests.map_span
#check HasTests.extendMatrices
#print axioms HasTests.extendMatrices
#check HasTests.pad_columns
#print axioms HasTests.pad_columns
end JointKernel

namespace Rectangular.PairBounds
open Slack.Widths
variable {A F K I : Type} [Field F] [Field K] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
    {R : Set (Pattern A)} {p b : A} {g : I → X p → X b → F} [Fintype I] {q e : ℕ}

/-- For two allowed axes the square-root budget does not depend on the
length of the generating list. No minimum-rank assertion is extended. -/
theorem extend_both (H : PairBounds R p b g e) (left : Allowed R p) (right : Allowed R b)
    (he : e ≤ q) (f : F →+* K) (u : JointField F (X p) (X b) →+* K)
    (hu : u.comp (algebraMap F _) = f) :
    HasTests (span K (Set.range fun i x y => f (g i x y))) (root q e) (root q e) := by
  subst f
  rw [root,min_eq_left he,add_comm]
  exact (H.both left right e.sqrt e.sqrt (Nat.lt_succ_sqrt e)).map_span u

/-- For one allowed axis use the logarithmic test bound, padding to the
common budget after transferring the tests. -/
theorem extend_first (H : PairBounds R p b g e) (left : Allowed R p)
    (size : Fintype.card I ≤ q) (he : e ≤ q) (f : F →+* K)
    (u : JointField F (Fin (rounds (Fintype.card I) e) × X b) Empty →+* K)
    (hu : u.comp (algebraMap F _) = f) :
    HasTests (span K (Set.range fun i x y => f (g i x y))) 0 (Slack.Widths.columns q e) := by
  subst f
  have tests := (low_iff _ _ _ _ ((finrank_range_le_card _).trans size)).mp
    (H.low_first left q size)
  have budget := columns_mono size e
  rw [min_eq_left he] at budget
  exact (tests.map_span u).pad_columns budget

#check extend_both
#print axioms extend_both
#check extend_first
#print axioms extend_first
end Rectangular.PairBounds

/-- One countable family of variables accommodates all finite auxiliary
lists, even if their lengths are chosen after the common field. -/
def HasJointLifts {F K : Type} [Field F] [Field K] (f : F →+* K) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y], ∃ u : JointField F X Y →+* K,
    u.comp (algebraMap F _) = f

theorem HasJointLifts.comp {F K L : Type} [Field F] [Field K] [Field L]
    {f : F →+* K} (hf : HasJointLifts f) (d : K →+* L) : HasJointLifts (d.comp f) := by
  intro X Y _ _
  obtain ⟨u,hu⟩ := hf X Y
  exact ⟨d.comp u, congrArg (fun v => d.comp v) hu⟩

private theorem joint_lifts {F : Type} [Field F] :
    HasJointLifts (algebraMap F (FractionRing (MvPolynomial ℕ F))) := by
  intro X Y _ _
  let σ := X ⊕ Y
  let a : σ → ℕ := Fin.val ∘ Fintype.equivFin σ
  have ia : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin σ).injective
  let L := FractionRing (MvPolynomial ℕ F)
  let r : MvPolynomial σ F →+* L :=
    (algebraMap (MvPolynomial ℕ F) L).comp (MvPolynomial.rename a).toRingHom
  have ir : Function.Injective r :=
    (IsFractionRing.injective _ L).comp (MvPolynomial.rename_injective a ia)
  refine ⟨IsFractionRing.lift ir, ?_⟩
  ext x
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply F (MvPolynomial σ F) (JointField F X Y),
    IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) L]
  exact congrArg (algebraMap (MvPolynomial ℕ F) L) ((MvPolynomial.rename a).commutes x)

/-- Simultaneously embed any finite family of extensions over the base,
together with every finite-variable joint field over each member. -/
theorem amalgam_joint {F J : Type} [Field F] [Fintype J] (E : J → Type) [∀ j, Field (E j)]
    (g : ∀ j, F →+* E j) :
    ∃ (K : Type) (_ : Field K) (_ : Infinite K) (h : F →+* K) (f : ∀ j, E j →+* K),
      (∀ j, (f j).comp (g j) = h) ∧ ∀ j, HasJointLifts (f j) := by
  let L := fun j => FractionRing (MvPolynomial ℕ (E j))
  obtain ⟨K,_,_,h,d,agree⟩ := amalgam L (fun j => (algebraMap (E j) (L j)).comp (g j))
  refine ⟨K,inferInstance,inferInstance,h,fun j => (d j).comp (algebraMap (E j) (L j)),agree,?_⟩
  exact fun j => joint_lifts.comp (d j)

#check HasJointLifts
#check HasJointLifts.comp
#print axioms HasJointLifts.comp
#check amalgam_joint
#print axioms amalgam_joint
end SliceCore.Block
