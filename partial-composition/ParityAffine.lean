module

public import ParityProduct
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset
open scoped Classical
variable {ι : Type}

lemma odd_mod (n : ℕ) : (n : ZMod 2) = 1 ↔ n%2 = 1 := by
  rw [← ZMod.val_natCast]
  exact ⟨fun h => congrArg ZMod.val h,fun h => ZMod.val_injective 2 h⟩

private lemma selected_sum {V : Type} [AddCommMonoid V] [Module (ZMod 2) V]
    (S : Finset ι) (w : ι → ZMod 2) (p : ι → V) :
    ∑ i ∈ S, w i • p i = ∑ i ∈ S.filter (fun i => w i = 1), p i := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (w i) with e|e <;> simp [e]

/-- Over the binary field every finite affine combination is the sum
    of an odd subset, with no bound on the size of the ambient space. -/
theorem affine_zero {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (p : ι → V) :
    (0 : V) ∈ affineSpan (ZMod 2) (Set.range p) ↔
      ∃ S : Finset ι, S.card % 2 = 1 ∧ ∑ i ∈ S, p i = 0 := by
  rw [mem_affineSpan_iff_eq_affineCombination]
  constructor
  · rintro ⟨S,w,one,e⟩
    rw [affineCombination_eq_linear_combination _ _ _ one,selected_sum] at e
    refine ⟨_,?_,e.symm⟩
    have h := selected_sum S w (fun _ => (1:ZMod 2))
    rw [← odd_mod]
    simpa only [smul_eq_mul,mul_one,sum_const,nsmul_eq_mul,one] using h.symm
  rintro ⟨S,odd,h⟩
  have one : ∑ _i ∈ S, (1:ZMod 2) = 1 := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (odd_mod _).mpr odd
  refine ⟨S,fun _ => 1,one,?_⟩
  rw [affineCombination_eq_linear_combination _ _ _ one]
  simpa only [one_smul] using h.symm

end PartialComposition.Secret.Linear.ParityPrice
