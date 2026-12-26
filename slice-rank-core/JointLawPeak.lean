module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section
noncomputable section
namespace SliceCore.JointLaw
open Classical Finset
open scoped ComplexOrder

variable {E X Y : Type} [Field E] [Fintype E] {s : ℕ}

/-- The character associated to the coefficient vector of a linear combination. -/
def dotChar (χ : AddChar E ℂ) (a : Fin s → E) : AddChar (Fin s → E) ℂ where
  toFun y := χ (a ⬝ᵥ y)
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by rw [dotProduct_add, χ.map_add_eq_mul]

variable (χ : AddChar E ℂ) (hχ : χ ≠ 1)

include hχ in
/-- Every character occurs exactly once, including over nonprime fields. -/
theorem dotChar_bijective : Function.Bijective (dotChar (s := s) χ) := by
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨?_, rfl⟩
  intro a b h
  funext i
  apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hχ)
  apply AddChar.ext
  intro x
  have e := DFunLike.congr_fun h (Pi.single i x)
  change χ (a ⬝ᵥ Pi.single i x) = χ (b ⬝ᵥ Pi.single i x) at e
  rw [dotProduct_single, dotProduct_single] at e
  exact e

include hχ in
private theorem orthogonality (z : Fin s → E) :
    (∑ a, χ (a ⬝ᵥ z)) = if z = 0 then (Fintype.card E : ℂ) ^ s else 0 := by
  calc
    _ = ∑ ψ : AddChar (Fin s → E) ℂ, ψ z :=
      Fintype.sum_bijective _ (dotChar_bijective χ hχ) _ _ (fun _ => rfl)
    _ = _ := by rw [AddChar.sum_apply_eq_ite, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

variable [Fintype X] [Fintype Y]

/-- Joint output probabilities for the uniform law on the input space. -/
def law (T : X → Fin s → E) (y : Fin s → E) : ℝ :=
  (∑ x, if T x = y then (1 : ℝ) else 0) / Fintype.card X

/-- The coefficient at `a` is the bias of the corresponding scalar combination. -/
def bias (T : X → Fin s → E) (a : Fin s → E) : ℂ :=
  (∑ x, χ (a ⬝ᵥ T x)) / Fintype.card X

variable (T : X → Fin s → E) (R : Y → Fin s → E)

theorem coefficient (a : Fin s → E) :
    ∑ y, (law T y : ℂ) * χ (a ⬝ᵥ y) = bias χ T a := by
  simp only [law, bias, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
    div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp [apply_ite Complex.ofReal, ite_mul]

include hχ in
theorem inversion (y : Fin s → E) :
    (law T y : ℂ) = ((Fintype.card E : ℂ) ^ s)⁻¹ *
      ∑ a, bias χ T a * χ (a ⬝ᵥ -y) := by
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero s (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  simp only [← coefficient χ T, sum_mul, mul_assoc, ← χ.map_add_eq_mul,
    ← dotProduct_add, ← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonality χ hχ, sub_eq_zero]
  simp [mul_ite, mul_comm]

variable [Nonempty X] [Nonempty Y]

include hχ in
private theorem difference (y : Fin s → E) :
    ((law R y - law T y : ℝ) : ℂ) = ((Fintype.card E : ℂ) ^ s)⁻¹ *
      ∑ a ∈ univ.erase 0, (bias χ R a - bias χ T a) * χ (a ⬝ᵥ -y) := by
  rw [Complex.ofReal_sub, inversion χ hχ R, inversion χ hχ T, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ 0)]
  simp [bias, Fintype.card_ne_zero]

include hχ in
/-- When every nonconstant coefficient increases, the triangle bound is exact
at zero. No reality or sign assumption on the individual laws' biases is needed
apart from the order on their differences. -/
theorem peak (hm : ∀ a, a ≠ 0 → bias χ T a ≤ bias χ R a) :
    univ.sup' univ_nonempty (fun y => |law R y - law T y|) = law R 0 - law T 0 ∧
    law R 0 - law T 0 = ((Fintype.card E : ℝ) ^ s)⁻¹ *
      ∑ a ∈ univ.erase 0, ‖bias χ R a - bias χ T a‖ := by
  have hz : law R 0 - law T 0 = ((Fintype.card E : ℝ) ^ s)⁻¹ *
      ∑ a ∈ univ.erase 0, ‖bias χ R a - bias χ T a‖ := by
    apply Complex.ofReal_injective
    rw [difference χ hχ T R, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [neg_zero, dotProduct_zero, χ.map_zero_eq_one, mul_one]
    exact Complex.eq_coe_norm_of_nonneg (sub_nonneg.mpr (hm a (mem_erase.mp ha).1))
  refine ⟨le_antisymm (sup'_le _ _ fun y _ => ?_) ?_, hz⟩
  · rw [hz, ← Real.norm_eq_abs, ← Complex.norm_real, difference χ hχ T R, norm_mul,
      norm_inv, norm_pow, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => by
      rw [norm_mul, χ.norm_apply, mul_one])
  · exact (le_abs_self _).trans (le_sup' (fun y => |law R y - law T y|) (mem_univ 0))

variable (q : ℕ) (C : ℝ) (P : (Fin s → E) → ℕ)
  (hb : ∀ a, a ≠ 0 → 0 ≤ bias χ T a ∧ bias χ T a ≤ bias χ R a ∧
    bias χ R a ≤ Complex.ofReal ((Fintype.card E : ℝ) ^ (-↑(min q (P a)) / C)))

include hχ hb in
/-- Joint output law, with the per-combination bias bounds supplied by the
analytic rank comparison. The rank at the zero combination is never used. -/
theorem rankProfile :
    univ.sup' univ_nonempty (fun y => |law R y - law T y|) = law R 0 - law T 0 ∧
    law R 0 - law T 0 ≤ ((Fintype.card E : ℝ) ^ s)⁻¹ *
      ∑ a ∈ univ.erase 0, (Fintype.card E : ℝ) ^ (-↑(min q (P a)) / C) := by
  obtain ⟨hp, hz⟩ := peak χ hχ T R fun a ha => (hb a ha).2.1
  refine ⟨hp, hz.trans_le (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))⟩
  intro a ha
  obtain ⟨hl, hm, hu⟩ := hb a (mem_erase.mp ha).1
  rw [← Complex.real_le_real, Complex.norm_of_nonneg' (sub_nonneg.mpr hm)]
  exact (sub_le_self _ hl).trans hu

include hχ hb in
/-- Uniform high rank saves the contribution of the constant character. -/
theorem uniform (hr : ∀ a, a ≠ 0 → q ≤ P a) (y : Fin s → E) :
    |law R y - law T y| ≤ (1 - ((Fintype.card E : ℝ) ^ s)⁻¹) *
      (Fintype.card E : ℝ) ^ (-(q : ℝ) / C) := by
  obtain ⟨hp, hu⟩ := rankProfile χ hχ T R q C P hb
  refine ((le_sup' (fun z => |law R z - law T z|) (mem_univ y)).trans_eq hp).trans
    (hu.trans_eq ?_)
  rw [sum_congr (s₂ := univ.erase 0) (g := fun _ => (Fintype.card E : ℝ) ^ (-(q : ℝ) / C))
    rfl (fun a ha => by rw [min_eq_left (hr a (mem_erase.mp ha).1)]),
    sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Nat.cast_sub Fintype.card_pos, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_one, ← mul_assoc, mul_sub, inv_mul_cancel₀ (by positivity), mul_one]

#check dotChar_bijective
#print axioms dotChar_bijective
#check coefficient
#print axioms coefficient
#check inversion
#print axioms inversion
#check peak
#print axioms peak
#check rankProfile
#print axioms rankProfile
#check uniform
#print axioms uniform
end SliceCore.JointLaw
end
