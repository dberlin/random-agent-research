module

public import AngularRootTransform

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Finset
open Set (Icc)

variable {N : ℕ} {T x ε : ℝ}

private lemma padded_eval (c : ℕ → ℕ → ℝ) (hN : 89 ≤ N) (T y : ℝ) :
    ∑ a ∈ range N, ∑ j ∈ range 1123,
      (if a < 89 ∧ j < 125 then c a j else 0) * T^a * y^j = Transform.eval 88 124 c T y := by
  rw [← sum_subset (range_mono hN) (fun a _ ha => by
    simp [show ¬ a < 89 from mt mem_range.mpr ha])]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_subset (range_mono (by decide : 125 ≤ 1123)) (fun j _ hj => by
    simp [show ¬ j < 125 from mt mem_range.mpr hj])]
  exact sum_congr rfl fun j hj => by rw [ite_eq_left ⟨mem_range.mp ha, mem_range.mp hj⟩]

/-- A single coefficient budget includes both the rounding inside the retained
rectangle and the full omitted tail. All normalized monomials have modulus ≤ 1. -/
theorem truncation (p c : ℕ → ℕ → ℝ) (hN : 89 ≤ N) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    (he : ∑ a ∈ range N, ∑ j ∈ range 1123,
      |p a j - (if a < 89 ∧ j < 125 then c a j else 0)| ≤ ε) :
    |(∑ a ∈ range N, ∑ j ∈ range 1123, p a j * T^a * (x/3.5)^j) -
      Transform.eval 88 124 c T (x/3.5)| ≤ ε := by
  have hy : |x/3.5| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3.5), div_le_one (by norm_num : (0:ℝ) < 3.5)]
    exact abs_le.mpr hx
  rw [← padded_eval c hN, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans he)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ht.1]
  calc
    _ ≤ |p a j - (if a < 89 ∧ j < 125 then c a j else 0)| * 1 * 1 := by
      gcongr
      · exact pow_le_one₀ ht.1 ht.2
      · exact pow_le_one₀ (abs_nonneg _) hy
    _ = _ := by rw [mul_one, mul_one]

end SphericalCovering.AngularLoss.AngularRoot.Cell
