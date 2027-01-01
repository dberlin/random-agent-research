module

public import PressurePairs
public import MomentPressure

@[expose] public section
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- Summing the tight frame identity over the normals leaves no room for any
nonzero squared inner products beyond each normal and its chosen antipode. -/
theorem signedONB_of_tight_antipodal {u : I → E} {θ : I → ℝ} {c : ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hθ : ∀ i, 0 < θ i) (hS : (∑ i, θ i) = d * c)
    (htight : ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = c * ‖x‖ ^ 2)
    (ha : ∀ i, ∃ j, u j = -u i) : IsSignedONB u := by
  choose m hm using ha
  have hself (i : I) : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hne (i : I) : m i ≠ i := by
    intro h
    have hneg := hm i
    rw [h] at hneg
    have hh := congrArg (fun x => ⟪x, u i⟫) hneg
    rw [inner_neg_left, hself] at hh
    norm_num at hh
  let g (i j : I) := θ j * ⟪u i, u j⟫ ^ 2 - (if i = j then θ j else 0) -
    (if i = m j then θ j else 0)
  have hg (i j : I) : 0 ≤ g i j := by
    by_cases h : i = j
    · subst i
      simp [g, hu, (hne j).symm]
    by_cases h' : i = m j
    · subst i
      simp [g, hm, inner_neg_left, hu, hne]
    simp only [g, ite_eq_right h, ite_eq_right h', sub_zero]
    exact mul_nonneg (hθ j).le (sq_nonneg _)
  have hsum : (∑ j, ∑ i, g i j) = 0 := by
    have hmain : (∑ j, ∑ i, θ j * ⟪u i, u j⟫ ^ 2) = 2 * d * c := by
      rw [Finset.sum_comm]
      simp only [htight, hu, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hmain, hS]
    ring
  refine signedONB_of_pairs hu m hm hne fun i j hij hij' => ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun i _ => hg i j)).mp hsum j (Finset.mem_univ j)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg i j)).mp hz i (Finset.mem_univ i)
  simp only [g, ite_eq_right hij, ite_eq_right hij', sub_zero] at h
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hθ j).ne')

theorem pressure_rigidity {u : I → E} {θ : I → ℝ} {t φ q r : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hr : r = 1 - 2 * t * φ / q)
    (hu : ∀ i, ‖u i‖ = 1) (hθ : ∀ i, 0 < θ i)
    (hrow : ∀ i, r * (2 - φ / (q * θ i)) ≤ pressureRow u θ t i)
    (ha : ∀ i, r * (2 - φ / (q * θ i)) = pressureRow u θ t i → ∃ j, u j = -u i)
    (hrev : 2 * d * φ / q ≤ ∑ i, θ i) : IsSignedONB u := by
  obtain ⟨hle, he⟩ := pressure_of_moments ht hq hr hu hθ hrow
  have hS := le_antisymm hle hrev
  obtain ⟨heq, htight⟩ := he hS
  exact signedONB_of_tight_antipodal hu hθ (by rw [hS]; ring) htight (fun i => ha i (heq i))

end GaussianOrthoplex
