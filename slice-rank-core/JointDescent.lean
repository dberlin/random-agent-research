module

public import JointLeading
public import JointCylinder
public import JointVariables
public import PairedExtension
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule MvPolynomial
open scoped MonomialOrder

variable {k σ X Y I : Type} [Field k]
local notation "E" => FractionRing (MvPolynomial σ k)

/-- The original generators are fixed while coefficients may be rational functions. -/
def liftGenerators (F : Type) [Field F] [Algebra k F] (g : I → X → Y → k) : I → X → Y → F :=
  fun i x y => algebraMap k F (g i x y)

def finiteOrder (σ : Type) [Fintype σ] : MonomialOrder σ :=
  letI := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  MonomialOrder.lex

/-- Placing a vector in one slice and filling the other entries with zeros
commutes with taking a common leading coefficient. -/
private theorem place {J : Type} (m : MonomialOrder σ) (S : Submodule E (I → E))
    (T : Submodule E (J → E)) (r : J → I) (b : J → Prop) [DecidablePred b]
    (into : ∀ w ∈ S, (fun j => if b j then w (r j) else 0) ∈ T)
    {v : I → k} (hv : v ∈ initialSpace m S) :
    (fun j => if b j then v (r j) else 0) ∈ initialSpace m T := by
  let L : (I → k) →ₗ[k] (J → k) := {
    toFun u j := if b j then u (r j) else 0
    map_add' u w := by ext j; by_cases h : b j <;> simp [h]
    map_smul' c u := by ext j; by_cases h : b j <;> simp [h] }
  suffices initialSpace m S ≤ (initialSpace m T).comap L from this hv
  apply span_le.mpr
  rintro u ⟨p,d,hp,dp,cp⟩
  apply subset_span (s := tops m T)
  refine ⟨fun j => if b j then p (r j) else 0, d, ?_, ?_, ?_⟩
  · convert into _ hp using 1
    funext j
    by_cases h : b j <;> simp [h]
  · intro j
    dsimp only
    split
    · exact dp _
    · rw [m.degree_zero]; exact m.toSyn_monotone bot_le
  · intro j
    by_cases h : b j <;> simp [h, L, cp]

private def flat (F : Type) [Field F] (W : Submodule F (X → Y → F)) :=
  W.map (LinearEquiv.curry F F X Y).symm.toLinearMap

private theorem inside (W : Submodule E (X → Y → E))
    (U : Submodule E (X → E)) (V : Submodule E (Y → E)) (m : MonomialOrder σ)
    [Fintype X] [Fintype Y] :
    flat k (cylinders (initialSpace m U) (initialSpace m V)) ≤
      initialSpace m (flat E (W ⊔ cylinders U V)) := by
  let T := flat E (W ⊔ cylinders U V)
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨B,hB,D,hD,rfl⟩ := mem_sup.mp hA
  rw [map_add]
  apply Submodule.add_mem
  · have part (y : Y) : (fun t : X × Y => if t.2 = y then B t.1 y else 0) ∈ initialSpace m T := by
      apply place m U T Prod.fst (fun t => t.2 = y) _ (v := fun x => B x y)
      · exact (mem_iInf _).mp hB y
      · intro w hw
        refine ⟨fun x z => if z = y then w x else 0, mem_sup_right (mem_sup_left ?_), rfl⟩
        refine (mem_iInf _).mpr fun z => ?_
        change (fun x => if z = y then w x else 0) ∈ U
        by_cases hz : z = y
        · simpa only [hz, ite_true] using hw
        · simp [hz, ← Pi.zero_def]
    convert (initialSpace m T).sum_mem (t := Finset.univ) (fun y _ => part y) using 1
    funext t
    change B t.1 t.2 = _
    simp [Finset.sum_apply]
  · have part (x : X) : (fun t : X × Y => if t.1 = x then D x t.2 else 0) ∈ initialSpace m T := by
      apply place m V T Prod.snd (fun t => t.1 = x) _ (v := D x)
      · exact (mem_iInf _).mp hD x
      · intro w hw
        refine ⟨fun z y => if z = x then w y else 0, mem_sup_right (mem_sup_right ?_), rfl⟩
        refine (mem_iInf _).mpr fun z => ?_
        change (fun y => if z = x then w y else 0) ∈ V
        by_cases hz : z = x
        · simpa only [hz, ite_true] using hw
        · simp [hz, ← Pi.zero_def]
    convert (initialSpace m T).sum_mem (t := Finset.univ) (fun x _ => part x) using 1
    funext t
    change D t.1 t.2 = _
    simp [Finset.sum_apply]

variable [Fintype X] [Fintype Y] [Fintype I]

/-- Specialize the whole sum at once. The two cylinder dimensions do not
change; their intersection with the constant space can only grow. -/
theorem specialize_price (m : MonomialOrder σ) (g : I → X → Y → k)
    (U : Submodule E (X → E)) (V : Submodule E (Y → E)) :
    finrank E (span E (Set.range (liftGenerators E g)) ⊓ cylinders U V : Submodule E (X → Y → E)) ≤
      finrank k (span k (Set.range g) ⊓ cylinders (initialSpace m U) (initialSpace m V) :
        Submodule k (X → Y → k)) := by
  let W := span E (Set.range (liftGenerators E g))
  let W₀ := span k (Set.range g)
  let C₀ := cylinders (initialSpace m U) (initialSpace m V)
  let C₁ := cylinders U V
  have left : flat k W₀ ≤ initialSpace m (flat E (W ⊔ C₁)) := by
    unfold flat W₀
    rw [map_span, ← Set.range_comp]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply subset_span
    refine ⟨fun t => C (g i t.1 t.2), 0, ?_, by simp, fun t => coeff_zero_C _⟩
    refine ⟨liftGenerators E g i, mem_sup_left (subset_span ⟨i, rfl⟩), ?_⟩
    funext t
    change algebraMap k E (g i t.1 t.2) = algebraMap (MvPolynomial σ k) E (C _)
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) E, MvPolynomial.algebraMap_eq]
  have total : finrank k (W₀ ⊔ C₀ : Submodule k (X → Y → k)) ≤ finrank E (W ⊔ C₁ : Submodule E (X → Y → E)) := by
    have h := Submodule.finrank_mono (sup_le left (inside W U V m))
    rw [finrank_initialSpace, flat, flat, flat, ← Submodule.map_sup, LinearEquiv.finrank_map_eq,
      LinearEquiv.finrank_map_eq] at h
    exact h
  have constant : finrank E W = finrank k W₀ := by
    rw [← (LinearEquiv.curry E E X Y).symm.finrank_map_eq,
      ← (LinearEquiv.curry k k X Y).symm.finrank_map_eq]
    unfold W W₀
    rw [map_span, ← Set.range_comp, map_span, ← Set.range_comp]
    have eq := Paired.rank_extension (algebraMap k E) (Matrix.of fun t : X × Y => fun i => g i t.1 t.2)
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at eq
    exact eq
  have size : finrank k C₀ = finrank E C₁ := by
    have h := finrank_cylinders (initialSpace m U) (initialSpace m V)
    rw [finrank_initialSpace, finrank_initialSpace] at h
    exact Nat.add_right_cancel (h.trans (finrank_cylinders U V).symm)
  have big := Submodule.finrank_sup_add_finrank_inf_eq W C₁
  have small := Submodule.finrank_sup_add_finrank_inf_eq W₀ C₀
  change finrank E (W ⊓ C₁ : Submodule E (X → Y → E)) ≤ finrank k (W₀ ⊓ C₀ : Submodule k (X → Y → k))
  omega

#check specialize_price
#print axioms specialize_price
end SliceCore.Block.JointKernel
