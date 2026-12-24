module

public import Upper

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial

/-- A common polynomial row relation survives every linear combination of the tensors. -/
theorem generic_mix {I V J F : Type} [Fintype I] [Fintype V] [Fintype J] [Field F]
    {k : ℕ} (T : J → (I → V) → F) (a : J → F) (s : I) (p : V → Poly k I V F)
    (hp : ∀ j c, p ⬝ᵥ generic k (T j) s c = 0) :
    ∀ c, p ⬝ᵥ generic k (fun x => ∑ j, a j * T j x) s c = 0 := by
  intro c
  have mix (v : V) : generic k (fun x => ∑ j, a j * T j x) s c v =
      ∑ j, C (a j) * generic k (T j) s c v := by
    simp only [generic, cols, map_sum, map_mul, Finset.sum_mul, Finset.ite_sum_zero,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_ite, mul_zero, mul_assoc]
  trans ∑ j, C (a j) * (p ⬝ᵥ generic k (T j) s c)
  · simp only [dotProduct, mix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
  · simp [hp]

#print axioms generic_mix
end SliceCore
