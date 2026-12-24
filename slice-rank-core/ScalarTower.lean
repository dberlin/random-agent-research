module

public import AllPatterns
public import Mathlib.RingTheory.HahnSeries.Summable

@[expose] public section
noncomputable section
namespace SliceCore.Block

/-- The scalars over which every operator in the family is linear. -/
private def commutingScalars {L Z : Type} [Field L] (D : Z → L →+ L) : Subfield L where
  carrier := {b | ∀ z x, D z (b * x) = b * D z x}
  zero_mem' := by intro z x; simp
  one_mem' := by intro z x; simp
  add_mem' := by
    intro a b ha hb z x
    rw [add_mul, map_add, ha, hb, add_mul]
  neg_mem' := by
    intro a ha z x
    rw [neg_mul, map_neg, ha, neg_mul]
  mul_mem' := by
    intro a b ha hb z x
    rw [mul_assoc, ha, hb, mul_assoc]
  inv_mem' := by
    intro a ha z x
    by_cases h : a = 0
    · simp [h]
    apply mul_left_cancel₀ h
    rw [← ha, mul_inv_cancel_left₀ h, mul_inv_cancel_left₀ h]

/-- Extend the operators coefficientwise. Monomials shift coefficients, giving an
infinite field of commuting scalars even when the ground field is finite. -/
theorem scalar_tower {F K Z : Type} [Field F] [Field K] (h : F →+* K) (d : Z → K →+ K)
    (hd : ∀ z a x, d z (h a * x) = h a * d z x) :
    ∃ (L : Type) (_ : Field L) (i : K →+* L) (B : Subfield L) (_ : Infinite B) (D : Z → L →+ L),
      (∀ a, i (h a) ∈ B) ∧ (∀ z b, b ∈ B → ∀ x, D z (b * x) = b * D z x) ∧
      ∀ z x, D z (i x) = i (d z x) := by
  let D (z : Z) : HahnSeries ℤ K →+ HahnSeries ℤ K :=
    { toFun := fun x => x.map (d z)
      map_zero' := HahnSeries.map_zero (d z).toZeroHom
      map_add' := fun _ _ => HahnSeries.map_add (d z) }
  let B := commutingScalars D
  have monomial (n : ℤ) (a : F) : HahnSeries.single n (h a) ∈ B := by
    intro z x
    apply HahnSeries.ext
    funext m
    change ((HahnSeries.single n (h a) * x).map (d z)).coeff m =
      (HahnSeries.single n (h a) * x.map (d z)).coeff m
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single_mul, hd]
  have inf : Infinite B := by
    let f : ℤ → B := fun n => ⟨HahnSeries.single n (h 1), monomial n 1⟩
    apply Infinite.of_injective f
    have h1 : h 1 ≠ 0 := by simp
    exact Function.LeftInverse.injective (g := fun b : B => b.val.order)
      (fun _ => HahnSeries.order_single h1)
  refine ⟨HahnSeries ℤ K, inferInstance, HahnSeries.C, B, inf, D,
    fun a => monomial 0 a, fun z _ hb => hb z, ?_⟩
  intro z x
  exact HahnSeries.map_single (d z).toZeroHom

#check scalar_tower
#print axioms scalar_tower
end SliceCore.Block
