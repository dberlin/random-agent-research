import Walsh

/-!
# Indicator autocorrelations

For a nonempty `X ⊆ 𝔽₂^d`, `ac X z = |X ∩ (X + z)| / |X|` (the function `g_X` of the paper).

* `wc_corr`: the coefficients of `z ↦ 2^(-d) ∑ x, H x K (x + z)` are `Ĥ(a) K̂(a)`.
* `wc_ac`: `ĝ_X(a) = 1̂_X(a)^2 / α` with `α = |X| / 2^d`; in particular `wc_ac_nonneg`.
* `wnorm_ac`: `A(g_X) = g_X(0) = 1`; `wc_ac_zero`: the mean of `g_X` is `α`.
-/

namespace WalshInverseNorm

open Finset

variable {d : ℕ}

/-- The correlation `z ↦ 2^(-d) ∑ x, H x K (x + z)`. -/
noncomputable def corr (H K : Cube d → ℝ) (z : Cube d) : ℝ :=
  ((2:ℝ) ^ d)⁻¹ * ∑ x, H x * K (x + z)

/-- The transform of a correlation is the product of the transforms. -/
theorem wc_corr (H K : Cube d → ℝ) (a : Cube d) : wc (corr H K) a = wc H a * wc K a := by
  have inner : ∀ x, ∑ z, K (x + z) * chi a z = chi a x * ∑ y, K y * chi a y := by
    intro x
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => ?_)
    simp only [Equiv.coe_addLeft]
    rw [chi_add_right]
    linear_combination (-(K (x + z) * chi a z)) * chi_mul_self a x
  have e1 : ∑ z, corr H K z * chi a z =
      ((2:ℝ) ^ d)⁻¹ * ∑ x, H x * ∑ z, K (x + z) * chi a z := by
    simp only [corr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => by ring))
  rw [wc, e1]
  simp_rw [inner]
  rw [wc, wc]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- Indicator of a finite set. -/
def ind (X : Finset (Cube d)) (x : Cube d) : ℝ := if x ∈ X then 1 else 0

/-- The normalized autocorrelation `g_X(z) = |X ∩ (X + z)| / |X|`. -/
noncomputable def ac (X : Finset (Cube d)) (z : Cube d) : ℝ :=
  (∑ x, ind X x * ind X (x + z)) / X.card

lemma ac_eq_card (X : Finset (Cube d)) (z : Cube d) :
    ac X z = ((X.filter fun x => x + z ∈ X).card : ℝ) / X.card := by
  rw [ac]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx => by simp [ind, hx])]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  by_cases h : x + z ∈ X <;> simp [ind, hx, h]

lemma ac_eq_corr (X : Finset (Cube d)) (z : Cube d) :
    ac X z = ((2:ℝ) ^ d / X.card) * corr (ind X) (ind X) z := by
  rw [ac, corr]
  field_simp

/-- **Coefficients of an autocorrelation**: `ĝ_X(a) = 1̂_X(a)^2 / α`, `α = |X|/2^d`. -/
theorem wc_ac (X : Finset (Cube d)) (a : Cube d) :
    wc (ac X) a = wc (ind X) a ^ 2 / ((X.card : ℝ) / 2 ^ d) := by
  have : ac X = fun z => ((2:ℝ) ^ d / X.card) * corr (ind X) (ind X) z :=
    funext (ac_eq_corr X)
  rw [this, wc_smul, wc_corr]
  by_cases hX : (X.card : ℝ) = 0
  · simp [hX]
  · field_simp

lemma wc_ac_nonneg (X : Finset (Cube d)) (a : Cube d) : 0 ≤ wc (ac X) a := by
  rw [wc_ac]; positivity

/-- The mean of `g_X` is the density `α`. -/
theorem wc_ac_zero (X : Finset (Cube d)) (hX : X.Nonempty) :
    wc (ac X) 0 = (X.card : ℝ) / 2 ^ d := by
  have h0 : wc (ind X) 0 = (X.card : ℝ) / 2 ^ d := by
    rw [wc]
    simp only [chi_zero_left, mul_one]
    rw [← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx => by simp [ind, hx])]
    rw [Finset.sum_congr rfl (fun x hx => by simp [ind, hx] : ∀ x ∈ X, ind X x = 1)]
    simp; ring
  have hc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  rw [wc_ac, h0]
  field_simp

/-- **`A(g_X) = g_X(0) = 1`** for nonempty `X`. -/
theorem wnorm_ac (X : Finset (Cube d)) (hX : X.Nonempty) : wnorm (ac X) = 1 := by
  have h1 : wnorm (ac X) = ac X 0 := by
    rw [wnorm, ← inversion (ac X) 0]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [chi_zero_right, mul_one, abs_of_nonneg (wc_ac_nonneg X u)]
  rw [h1, ac_eq_card]
  have : X.filter (fun x => x + 0 ∈ X) = X := by
    ext x; simp only [add_zero, Finset.mem_filter, and_self]
  rw [this]
  have hc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  field_simp

end WalshInverseNorm
