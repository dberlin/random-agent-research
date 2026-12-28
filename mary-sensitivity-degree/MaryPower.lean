module

public import MaryDegree
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {ι : Type} [Fintype ι] [LinearOrder ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {B : Type} [Fintype B] (f : (∀ i, A i) → B) (t : ∀ i, A i → ℝ)
  (ht : ∀ i, Function.Injective (t i)) (hm : ∀ i, 2 ≤ Fintype.card (A i)) (r : B → ℝ)

include ht hm in
/-- The numerical support bound of Theorem 3 follows also from the stronger
spectral theorem, without rounding the domain or lifting the function. -/
theorem binary_power_bound {b₀ b₁ : B} (hb : ∀ x, f x = b₀ ∨ f x = b₁)
    {μ : Exponent A} (hc : coeff t (r ∘ f) μ ≠ 0) :
    ∑ i ∈ active μ, ((2 : ℝ) ^ Nat.log 2 (Fintype.card (A i))) / 2 ≤
      (directional f b₀ : ℝ) * directional f b₁ := by
  refine le_trans ?_ ((unit_support f t ht hm r hc).trans (spectral_sq_le_directional f hb))
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have h := hm i
  have hp := Nat.pow_log_le_self 2 (show Fintype.card (A i) ≠ 0 by omega)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast (show 2 ^ Nat.log 2 (Fintype.card (A i)) ≤ (Fintype.card (A i) - 1) * 2 by omega)

include ht in
lemma degree_pos_of_ne (h : (∀ i, A i) → ℝ) {x y : ∀ i, A i} (hne : h x ≠ h y) :
    0 < degree t h := by
  by_contra! hd
  apply hne
  rw [← evaluate_coeff t ht h x, ← evaluate_coeff t ht h y]
  apply sum_congr rfl
  intro μ _
  by_cases hc : coeff t h μ = 0
  · rw [hc, zero_mul, zero_mul]
  have hs : ∑ i, (μ i).val ≤ degree t h := le_sup
    (f := fun ν : Exponent A => ∑ i, (ν i).val) (mem_filter.mpr ⟨mem_univ μ, hc⟩)
  have hz (i : ι) : (μ i).val = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := fun j => (μ j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hs.trans hd))
  simp only [hz, pow_zero]

include ht hm in
/-- The strict sensitivity consequences of Theorem 3 hold even without the
power-of-two assumption on the alphabets. -/
theorem strict_constants (hr : Function.Injective r) :
    (1 / 2 : ℝ) * Real.sqrt (degree t (r ∘ f)) ≤ sensitivity f ∧
    (0 < degree t (r ∘ f) → (1 / 2 : ℝ) * Real.sqrt (degree t (r ∘ f)) < sensitivity f) ∧
    (∀ x y, f x ≠ f y → (1 / Real.sqrt 2) * Real.sqrt (degree t (r ∘ f)) < sensitivity f) := by
  have hs := (sensitivity_degree f t ht hm r).1.trans (spectral_le_sensitivity f)
  refine ⟨(mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans hs,
    fun hd => ?_, fun x y hxy => ?_⟩
  · exact (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      (by norm_num : (1 / 2 : ℝ) < 1)).trans_le hs
  · have hd := degree_pos_of_ne t ht (r ∘ f) (x := x) (y := y) (hr.ne hxy)
    have h₂ : 1 < Real.sqrt 2 := by norm_num [Real.lt_sqrt]
    exact (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      ((div_lt_one (zero_lt_one.trans h₂)).mpr h₂)).trans_le hs

end MarySensitivity
