module

public import Thm6_DimensionLabels
public import Thm6_Bias

/-!
# Theorem 6: necessary dimension and bias for affine-input gates

The ambient addresses are parameterized by an arbitrary affine chart `D`.
For an injective chart, uniform coordinates give the uniform law on its image.
We do not need injectivity of `D`: the same bound holds with multiplicities.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor

open Finset Real Thm6S
open scoped Classical

noncomputable section

variable {a z M k d s : ℕ} {τ : ℝ}

/-- Pairwise absolute mean signs of the differences on the original domain. -/
def Network.Separated (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a) (τ : ℝ) : Prop :=
  ∀ y y', y ≠ y' → |avg fun x => sgn (C.bit (D x) y + C.bit (D x) y')| ≤ τ

/-- Build the cover on any embedded affine subcube. Its correlations are
still measured on the whole `z`-dimensional cube. -/
theorem Network.cover (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (h : C.Separated D τ) (E : Vec d →ᵃ[ZMod 2] Vec z) (he : Function.Injective E) :
    Nonempty (BiasCover (fun y x => sgn (C.bit (D x) y)) (univ.image E) (Label k d) τ) := by
  obtain ⟨base, flip, label, hp⟩ := C.expansion (D.comp E)
  refine ⟨{
    unit := fun _ _ => abs_sgn _
    corr := ?_
    label := label
    pattern := fun p x => sgn (base (Function.invFun E x) + evaluate p (Function.invFun E x))
    sign := fun y => sgn (flip y)
    sign_unit := fun _ => abs_sgn _
    agree := ?_
  }⟩
  · intro y y' hy
    have H := h y y' hy
    simp only [avg, abs_div, Nat.abs_cast, sgn_add] at H
    exact (div_le_iff₀ (by positivity)).mp H
  · intro y x hx
    obtain ⟨u, -, rfl⟩ := mem_image.mp hx
    rw [Function.leftInverse_invFun he u]
    change sgn (flip y) * sgn (C.bit ((D.comp E) u) y) = _
    rw [hp, sgn_add, ← mul_assoc, sgn_mul_self, one_mul]

/-- A coordinate subcube: keep the first `d` bits and set all others to zero. -/
def pad (z d : ℕ) : Vec d →ₗ[ZMod 2] Vec z where
  toFun x i := if hi : i.val < d then x ⟨i.val, hi⟩ else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' r x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem pad_injective (hd : d ≤ z) : Function.Injective (pad z d) := by
  intro x y h
  funext i
  simpa [pad, i.isLt] using congrFun h (i.castLE hd)

private theorem card_vec (z : ℕ) : Fintype.card (Vec z) = 2 ^ z := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem subcube_density (hs : s ≤ z) :
    1 / (2 : ℝ) ^ s * Fintype.card (Vec z) ≤ (univ.image (pad z (z - s))).card := by
  rw [card_image_of_injective _ (pad_injective (Nat.sub_le z s)), card_univ,
    card_vec, card_vec, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_of_eq
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hs]

/-- The refined inequality holds for every `0 ≤ s ≤ z` with `τ < 2⁻ˢ`. -/
theorem Network.bias (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (h : C.Separated D τ) (hs : s ≤ z) (ht : τ < 1 / (2 : ℝ) ^ s) :
    (M : ℝ) ≤ L k (z - s) + logb 2 ((1 - τ) / (1 / (2 : ℝ) ^ s - τ)) := by
  obtain ⟨cover⟩ := C.cover D h (pad z (z - s)).toAffineMap (pad_injective (Nat.sub_le z s))
  exact theorem6_bias cover (card_vec M) (card_label k (z - s)).le (subcube_density hs) ht

/-- Taking `s = 0` forces the actual minimum dimension, not just a count
of possible labels. -/
theorem Network.dimension (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (h : C.Separated D τ) (ht : τ < 1) : M ≤ L k z ∧ a₀ k M ≤ z := by
  have H := C.bias D h (Nat.zero_le z) (by simpa using ht)
  have hL : M ≤ L k z := by
    simpa [div_self (sub_ne_zero.mpr ht.ne')] using H
  exact ⟨hL, a₀_le hL⟩

/-- The finite gap behind the surplus-dimension exponent bound. -/
theorem Network.bias_exponent (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (h : C.Separated D τ) (hs : s ≤ z) (hτ : 0 ≤ τ)
    (gap : L k (z - s) + (s + 1) < M) :
    1 / (2 : ℝ) ^ (s + 1) < τ ∧ logb 2 (1 / τ) < (s : ℝ) + 1 := by
  obtain ⟨cover⟩ := C.cover D h (pad z (z - s)).toAffineMap (pad_injective (Nat.sub_le z s))
  exact theorem6_bias_exponent cover (card_vec M) (card_label k (z - s)).le
    (subcube_density hs) hτ gap

#print axioms Network.cover
#print axioms Network.bias
#print axioms Network.dimension
#print axioms Network.bias_exponent

end

end SelectiveLookup.Thm6.AffineXor
