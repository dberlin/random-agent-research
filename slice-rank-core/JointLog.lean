module

public import JointHalf
public import JointFresh
public import JointSupplied
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y I : Type} [Field F] [Fintype X] [Fintype Y]

/-- The price is hereditary. All variables are in one field, and each
step differentiates only with respect to the new column. -/
theorem geometric_kernel (W : Submodule F (X → Y → F)) {h : ℕ} (y : Fin h → Y → F)
    (e : ℕ) (price : ∀ U : Submodule F (X → F),
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e)
    (der : ∀ i j, ∃ D : Derivation ℤ F F,
      (∀ t k, D (y t k) = if (i,j) = (t,k) then 1 else 0) ∧
      ∀ M ∈ W, derivative D M ∈ W) :
    finrank F (columnKernel W y) ≤ e + (finrank F W - e) / 2^h := by
  let d (n : ℕ) := finrank F (before W y n)
  have step (n : ℕ) (hn : n < h) : 2 * d (n+1) ≤ d n + e := by
    let i : Fin h := ⟨n, hn⟩
    have dy := before_partials W y i (der i)
    change 2 * finrank F (before W y (i.val + 1)) ≤ finrank F (before W y i.val) + e
    rw [before_succ] at dy ⊢
    exact half_step _ _ _ (fun U => (Submodule.finrank_mono
      (inf_le_inf_right _ (show before W y i.val ≤ W from inf_le_left))).trans (price U)) dy
  have result := iterate_half d h e step
  unfold d at result
  rw [before_end W y, before_zero W y] at result
  exact result

variable [Fintype I]

/-- The bound uses the number of supplied positions, without assuming that
they are independent. The preceding lemma uses the actual dimension. -/
theorem generic_geometric (g : I → X → Y → F) (h e : ℕ)
    (price : ∀ U : Submodule F (X → F),
      finrank F (span F (Set.range g) ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e) :
    let K := JointField F (Fin h × Y) Empty
    let W := span K (Set.range (liftGenerators K g))
    let y : Fin h → Y → K := fun t j => jointX F (t,j)
    finrank K (columnKernel W y) ≤ e + (Fintype.card I - e) / 2^h := by
  intro K W y
  have size : finrank K W ≤ Fintype.card I := finrank_range_le_card _
  refine le_trans (geometric_kernel W y e ?_ ?_)
    (Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right size e)) _)
  · intro U
    let m := finiteOrder ((Fin h × Y) ⊕ Empty)
    have hz : initialSpace m (⊥ : Submodule K (Y → K)) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [finrank_initialSpace, finrank_bot]
    refine (specialize_price m g U ⊥).trans ?_
    rw [hz, ← finrank_initialSpace m U]
    exact price _
  · intro i j
    obtain ⟨D,dx,_,dc⟩ := exists_partialX (Y := Empty) F (i,j)
    refine ⟨D, ?_, fun M hm => derivative_span (liftGenerators K g) D
      (fun a u v => dc (g a u v)) hm⟩
    intro t k
    rw [show y t k = jointX F (t,k) from rfl, dx]
    by_cases eq : (i,j) = (t,k)
    · rw [ite_eq_left eq, ite_eq_left eq]
    · rw [ite_eq_right eq, ite_eq_right eq]

def rounds (m e : ℕ) := Nat.log 2 (m - e) + 1

theorem logarithmic_columns (g : I → X → Y → F) (e : ℕ)
    (price : ∀ U : Submodule F (X → F),
      finrank F (span F (Set.range g) ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e) :
    let h := rounds (Fintype.card I) e
    let K := JointField F (Fin h × Y) Empty
    HasTests (span K (Set.range (liftGenerators K g))) 0 (h + e) := by
  intro h K
  let W := span K (Set.range (liftGenerators K g))
  let y : Fin h → Y → K := fun t j => jointX F (t,j)
  cases isEmpty_or_nonempty Y with
  | inl empty => exact ⟨0,0,fun _ _ _ _ => Subsingleton.elim _ _⟩
  | inr nonempty =>
    have : Nonempty ((Fin h × Y) ⊕ Empty) := ⟨.inl (⟨0,Nat.succ_pos _⟩,nonempty.some)⟩
    let : Infinite K := Infinite.of_injective _
      (IsFractionRing.injective (MvPolynomial ((Fin h × Y) ⊕ Empty) F) K)
    have small : Fintype.card I - e < 2^h := Nat.lt_pow_succ_log_self (by decide) _
    have bound : finrank K (columnKernel W y) ≤ e := by
      simpa only [Nat.div_eq_of_lt small, Nat.add_zero] using generic_geometric g h e price
    obtain ⟨c,det⟩ := column_finish W y e bound
    exact columns_tests W y c det

#check geometric_kernel
#print axioms geometric_kernel
#check generic_geometric
#print axioms generic_geometric
#check logarithmic_columns
#print axioms logarithmic_columns
end SliceCore.Block.JointKernel
