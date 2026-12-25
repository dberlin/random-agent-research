module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical MvPolynomial

variable {V F : Type} [Field F] {m : ℕ}

private theorem variables_le_height (F : Type) [Field F] (s : Finset V) :
    (s.card : ℕ∞) ≤ (Ideal.span (X '' (s : Set V) : Set (MvPolynomial V F))).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    let P (t : Finset V) := Ideal.span (X '' (t : Set V) : Set (MvPolynomial V F))
    have prime (t) : (P t).IsPrime := span_X_image_isPrime _
    have strict : P s < P (insert v s) := by
      apply lt_of_le_not_ge (Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr
        (Finset.subset_insert _ _))))
      intro h
      have mem : X v ∈ P s :=
        h (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
      unfold P at mem
      rw [span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at mem
      simp [hv, X_ne_zero] at mem
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

/-- Keep the height bound itself: a row can charge an equation even
when it kills no individual variable. -/
theorem small_prime_height [Finite V] (g : Fin m → MvPolynomial V F)
    (zero : ∀ j, constantCoeff (g j) = 0) :
    ∃ P : Ideal (MvPolynomial V F), P.IsPrime ∧ (∀ j, g j ∈ P) ∧ P.height ≤ m := by
  let s := Finset.univ.image g
  have sub : Ideal.span (s : Set (MvPolynomial V F)) ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact zero j
  obtain ⟨P, hp⟩ := Ideal.nonempty_minimalPrimes
    (ne_top_of_le_ne_top (RingHom.ker_isPrime constantCoeff).ne_top sub)
  refine ⟨P, hp.isPrime, fun j => hp.le (Ideal.subset_span
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))), ?_⟩
  have card : s.card ≤ m := Finset.card_image_le.trans (by simp)
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans (by exact_mod_cast card)

theorem card_le_of_height {P : Ideal (MvPolynomial V F)} (bound : P.height ≤ m)
    (t : Finset V) (ht : ∀ v ∈ t, X v ∈ P) : t.card ≤ m := by
  have h : Ideal.span (X '' (t : Set V) : Set (MvPolynomial V F)) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact ht v hv
  exact_mod_cast (variables_le_height F t).trans ((Ideal.height_mono h).trans bound)

#check small_prime_height
#print axioms small_prime_height
#check card_le_of_height
#print axioms card_le_of_height
end SliceCore.Block.Rectangular.MonomialCover
