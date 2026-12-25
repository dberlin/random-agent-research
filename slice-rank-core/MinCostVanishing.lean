module

public import SharedSpace
public import Sections
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Rect
open Classical Module

section Duality
variable {F A : Type} [Field F] [Fintype A]

/-- Common kernel of the functionals with coefficient vectors in `W`. -/
def dotPerp (W : Submodule F (A → F)) : Submodule F (A → F) :=
  W.dualAnnihilator.comap (dotProductEquiv F A).toLinearMap

theorem mem_dotPerp {W : Submodule F (A → F)} {x : A → F} :
    x ∈ dotPerp W ↔ ∀ y ∈ W, y ⬝ᵥ x = 0 := by
  rw [dotPerp, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  change (∀ y ∈ W, x ⬝ᵥ y = 0) ↔ _
  simp only [dotProduct_comm x]

theorem finrank_dotPerp (W : Submodule F (A → F)) :
    finrank F (dotPerp W) = finrank F ((A → F) ⧸ W) :=
  ((dotProductEquiv F A).ofSubmodule' W.dualAnnihilator).finrank_eq.trans
    (Subspace.quotEquivAnnihilator W).finrank_eq.symm

theorem dotPerp_dotPerp (W : Submodule F (A → F)) : dotPerp (dotPerp W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact mem_dotPerp.mpr fun y hy => (dotProduct_comm _ _).trans (mem_dotPerp.mp hy x hx)
  · have h := (dotPerp W).finrank_quotient_add_finrank
    rw [finrank_dotPerp W] at h
    rw [finrank_dotPerp]
    have := W.finrank_quotient_add_finrank
    omega

end Duality

variable {I F : Type} [Field F] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

/-- Sum a product-alphabet test vector over each fibre of its own projection. -/
private def marginal (i : I) (u : (∀ i, X i) → F) (v : X i) :=
  ∑ w, if w i = v then u w else 0

private theorem marginal_dot (i : I) (f : X i → F) (u : (∀ i, X i) → F) :
    f ⬝ᵥ marginal i u = (fun w => f (w i)) ⬝ᵥ u := by
  simp only [dotProduct, marginal, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem test_pad_marginal (T : (∀ i, X i) → F) (u : I → (∀ i, X i) → F) :
    test (pad T) u = ∑ x, T x * ∏ i, marginal i (u i) (x i) := by
  simp only [marginal, Fintype.prod_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (fun i => w i i)]
  · simp [pad]
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi)))
  · simp

/-- Vanishing criterion directly on unequal alphabets, with the entire ordered
list fixed. It also covers empty alphabets and an empty list. -/
theorem uses_iff_vanishes (T : (∀ i, X i) → F) {k : ℕ} (slot : Fin k → I)
    (f : ∀ j, X (slot j) → F) :
    Uses T slot f ↔ ∀ h : ∀ i, X i → F, (∀ j, f j ⬝ᵥ h (slot j) = 0) →
      (∑ x, T x * ∏ i, h i (x i)) = 0 := by
  by_cases ne : Nonempty (∀ i, X i)
  · let _ : ∀ i, Nonempty (X i) := fun i => ⟨ne.some i⟩
    rw [uses_pad]
    constructor
    · intro van h hh
      let u (i : I) (w : ∀ i, X i) := if embed i (w i) = w then h i (w i) else 0
      have right (i : I) : marginal i (u i) = h i := by
        funext v
        unfold marginal
        rw [Finset.sum_eq_single (embed i v)]
        · simp [u, embed]
        · intro w _ hw
          by_cases e : w i = v
          · simp [u, e, Ne.symm hw]
          · simp [e]
        · simp
      have eq := van u (fun j => by rw [← marginal_dot, right, hh])
      simpa only [test_pad_marginal, right] using eq
    · intro van u hu
      rw [test_pad_marginal]
      exact van (fun i => marginal i (u i)) fun j => by rw [marginal_dot]; exact hu j
  · let _ := not_nonempty_iff.mp ne
    exact ⟨fun _ _ _ => Fintype.sum_empty _, fun _ =>
      ⟨0, fun _ _ _ _ => rfl, fun x => isEmptyElim x⟩⟩

private theorem contraction_dot_update (T : (∀ i, X i) → F) (s : I)
    (h : ∀ i, X i → F) (v : X s → F) :
    contraction T s h ⬝ᵥ v = ∑ x, T x * ∏ i, Function.update h s v i (x i) := by
  simp only [dotProduct, contraction, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_assoc,
    ← Finset.prod_erase_mul _ (fun i => Function.update h s v i (x i)) (Finset.mem_univ s),
    Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- For fixed input spaces, the contraction space is the least allowed
output factor span. The value of `H s` is immaterial. -/
theorem contractedSpace_le_iff (T : (∀ i, X i) → F) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (W : Submodule F (X s → F)) :
    contractedSpace T s H ≤ W ↔ ∀ h : ∀ i, X i → F, (∀ i, i ≠ s → h i ∈ H i) →
      h s ∈ dotPerp W → (∑ x, T x * ∏ i, h i (x i)) = 0 := by
  constructor
  · intro incl h hh hs
    have eq := mem_dotPerp.mp hs _ (incl (Submodule.subset_span ⟨h, hh, rfl⟩))
    rwa [contraction_dot_update, Function.update_eq_self] at eq
  · intro van
    apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, rfl⟩
    rw [← dotPerp_dotPerp W]
    apply mem_dotPerp.mpr
    intro v hv
    rw [dotProduct_comm, contraction_dot_update]
    exact van _ (fun i hi => by rw [Function.update_of_ne hi]; exact hh i hi)
      (by rw [Function.update_self]; exact hv)

#check uses_iff_vanishes
#print axioms uses_iff_vanishes
#check contractedSpace_le_iff
#print axioms contractedSpace_le_iff
end SliceCore.Rect
