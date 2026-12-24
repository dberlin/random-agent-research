module

public import JointList
public import JointQuotient
public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule JointKernel

namespace JointKernel
variable {F X Y : Type} [Field F]

def HasTests (W : Submodule F (X → Y → F)) (s t : ℕ) : Prop :=
  ∃ (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)), Detects W r c

private def dot [Fintype X] (x : X → F) : Dual F (X → F) where
  toFun v := ∑ i, x i * v i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a _ := by simp [Finset.mul_sum, mul_left_comm a]

variable [Fintype X] [Fintype Y]

theorem kernel_tests [Infinite F] (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (e a b : ℕ) (size : e < (a+1)*(b+1)) (bound : finrank F (kernel W x y) ≤ e) :
    HasTests W (a+1) (b+1) := by
  obtain ⟨r,c,det⟩ := rectangle_test (kernel W x y) a b (bound.trans_lt size)
  refine ⟨Fin.cons (dot x) r, Fin.cons (dot y) c, fun M hm hr hc => det M ⟨hm,?_⟩ ?_ ?_⟩
  · have R := hr 0
    have C := hc 0
    rw [Fin.cons_zero] at R C
    exact Prod.ext C R
  · intro i j
    have h := hr i.succ
    rw [Fin.cons_succ] at h
    exact congrFun h j
  · intro i j
    have h := hc i.succ
    rw [Fin.cons_succ] at h
    exact congrFun h j

omit [Fintype X] in
theorem columns_tests (W : Submodule F (X → Y → F)) {h n : ℕ}
    (y : Fin h → Y → F) (c : Fin n → Y → F)
    (det : ∀ M ∈ W, columnEvaluation y M = 0 → columnEvaluation c M = 0 → M = 0) :
    HasTests W 0 (h + n) := by
  refine ⟨Fin.elim0, Fin.append (dot ∘ y) (dot ∘ c), fun M hm _ hc => det M hm ?_ ?_⟩
  · funext i
    have z := hc (Fin.castAdd n i)
    rw [Fin.append_left] at z
    exact z
  · funext i
    have z := hc (Fin.natAdd h i)
    rw [Fin.append_right] at z
    exact z

end JointKernel
namespace Rectangular
variable {A F I : Type} [Field F] [Fintype A] {X : A → Type} {R : Set (Pattern A)}
    {p q r : A} {T : (∀ i, X i) → F} {l : ℕ} [∀ i, Fintype (X i)] [Fintype I]

/-- All three conclusions refer to the same projected generators. Only the
contractions use extension fields; minimality is measured in the given field. -/
structure PairBounds (R : Set (Pattern A)) (p q : A) (G : I → X p → X q → F) (e : ℕ) : Prop where
  price : ∀ (U : Submodule F (X p → F)) (V : Submodule F (X q → F)),
    (U = ⊥ ∨ Allowed R p) → (V = ⊥ ∨ Allowed R q) →
    finrank F (span F (Set.range G) ⊓ cylinders U V : Submodule F (X p → X q → F)) ≤
      finrank F U + finrank F V + e
  both : Allowed R p → Allowed R q → ∀ a b : ℕ, e < (a+1)*(b+1) →
    let K := JointField F (X p) (X q)
    HasTests (span K (Set.range (liftGenerators K G))) (a+1) (b+1)
  first : Allowed R p → ∀ h : ℕ, 0 < h →
    let K := JointField F (Fin h × X q) Empty
    HasTests (span K (Set.range (liftGenerators K G))) 0 (h + (Fintype.card I / h + e))

variable [Nonempty A]

theorem PairPresentation.bounds {Z : Type} {g : I → X p → X q → F}
    (P : PairPresentation R p q T g Z) (hr : R.Nonempty) (e : ℕ) (near : P.cost ≤ rank hr T + e)
    (G : I → X p → X q → F) (lift : ∀ i, G i - g i ∈ cylinders P.U P.V) : PairBounds R p q G e := by
  refine ⟨fun U V left right => ?_, fun left right a b size => ?_, fun left h pos => ?_⟩
  · apply Joint.local_price G _ _ P.row _ e (P.projected G lift)
    exact fun J _ u _ h => P.budget hr e near G lift U V left right J u h
  · let K := JointField F (X p) (X q)
    let W := span K (Set.range (liftGenerators K G))
    cases isEmpty_or_nonempty (X p ⊕ X q) with
    | inl empty =>
      let : IsEmpty (X p) := ⟨fun x => empty.false (.inl x)⟩
      exact ⟨0,0,fun _ _ _ _ => Subsingleton.elim _ _⟩
    | inr nonempty =>
      let : Infinite K := Infinite.of_injective _
        (IsFractionRing.injective (MvPolynomial (X p ⊕ X q) F) K)
      apply kernel_tests W (jointX F) (jointY F) e a b size
      apply generic_pair G e _ P.row (P.projected G lift)
      exact fun U V J _ u _ h => P.budget hr e near G lift U V (.inr left) (.inr right) J u h
  · obtain ⟨c,det⟩ := P.detect_columns hr h e pos near G lift left
    exact columns_tests _ _ c det

/-- The local price and detecting lists of Theorem 24 directly from a supplied
near-shortest realization. The two quotient kernels are exactly the spans of
its singleton factors; no independence or replacement assumption is required. -/
theorem Supplied.quotient_tests (d : Supplied R T l) (ne : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (x₀ : ∀ i, X i) (hr : R.Nonempty) (e : ℕ) (near : l ≤ rank hr T + e) :
    ∃ (P : Module.End F (X p → F)) (Q : Module.End F (X q → F)),
      LinearMap.ker P = span F (Set.range (d.singles p x₀)) ∧
      LinearMap.ker Q = span F (Set.range (d.singles q x₀)) ∧
      LinearMap.ker (strip P Q) = cylinders (LinearMap.ker P) (LinearMap.ker Q) ∧
      PairBounds R p q (strip P Q ∘ d.pairs p q x₀) e := by
  obtain ⟨D,cost,u,v⟩ := d.presentation ne rp rq x₀
  obtain ⟨P,Q,hP,hQ,k,lift⟩ := strip_exists D.U D.V
  refine ⟨P,Q,hP.trans u,hQ.trans v,by rw [hP,hQ,k],?_⟩
  exact D.bounds hr e (cost.trans near) _ (fun i => lift _)

#check kernel_tests
#print axioms kernel_tests
#check columns_tests
#print axioms columns_tests
#check PairPresentation.bounds
#print axioms PairPresentation.bounds
#check Supplied.quotient_tests
#print axioms Supplied.quotient_tests
end Rectangular
end SliceCore.Block
