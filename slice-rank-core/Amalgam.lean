module

public import Generated
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
open scoped TensorProduct

/-- A residue field of the tensor product receives both fields over their common base. -/
private theorem amalgam_pair {F A B : Type} [Field F] [Field A] [Field B]
    (f : F →+* A) (g : F →+* B) :
    ∃ (K : Type) (_ : Field K) (i : A →+* K) (j : B →+* K), i.comp f = j.comp g := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (A ⊗[F] B)
  let := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  refine ⟨_, inferInstance, q.comp Algebra.TensorProduct.includeLeftRingHom,
    q.comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  exact congrArg (fun m : F →+* A ⊗[F] B => q.comp m)
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap

/-- Embed finitely many extensions into a single infinite field, agreeing on the base. -/
theorem amalgam {F J : Type} [Field F] [Fintype J] (E : J → Type) [∀ j, Field (E j)]
    (g : ∀ j, F →+* E j) :
    ∃ (K : Type) (_ : Field K) (_ : Infinite K) (h : F →+* K) (e : ∀ j, E j →+* K),
      ∀ j, (e j).comp (g j) = h := by
  have aux (s : Finset J) : ∃ (K : Type) (_ : Field K) (_ : Infinite K) (h : F →+* K),
      ∀ j ∈ s, ∃ e : E j →+* K, e.comp (g j) = h := by
    induction s using Finset.induction_on with
    | empty =>
      have hinf := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) (RatFunc F))
      exact ⟨RatFunc F, inferInstance, hinf, algebraMap F (RatFunc F), by simp⟩
    | @insert j s _ ih =>
      obtain ⟨L, _, _, f, hf⟩ := ih
      obtain ⟨K, _, i, e, he⟩ := amalgam_pair f (g j)
      refine ⟨K, inferInstance, Infinite.of_injective i i.injective, i.comp f, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨e, he.symm⟩
      obtain ⟨d, hd⟩ := hf k hk
      exact ⟨i.comp d, congrArg (fun m => i.comp m) hd⟩
  obtain ⟨K, _, _, h, hh⟩ := aux Finset.univ
  choose e he using fun j => hh j (Finset.mem_univ j)
  exact ⟨K, inferInstance, inferInstance, h, e, he⟩

/-- Project onto the embedded field by a linear functional taking one to one. -/
theorem retract_field {E K : Type} [Field E] [Field K] (e : E →+* K) :
    ∃ r : K →+ E, (∀ x, r (e x) = x) ∧ ∀ a b, r (e a * b) = a * r b := by
  let := e.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : K) ≠ 0)
  have hm (a : E) (b : K) : r (e a * b) = a * r b := r.map_smul a b
  refine ⟨r.toAddMonoidHom, fun x => ?_, hm⟩
  change r (e x) = x
  simpa only [mul_one, hr] using hm x 1

#print axioms amalgam
#print axioms retract_field
end SliceCore.Block
