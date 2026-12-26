module

public import Mathlib

@[expose] public section

namespace PachSelection

open Polynomial

/-- Upper half-plane nonvanishing excludes nonreal roots in conjugate pairs. -/
private theorem exists_real_root_of_stable (A : Polynomial ℝ) (hd : A.natDegree ≠ 0)
    (hu : ∀ z : ℂ, 0 < z.im → aeval z A ≠ 0) : ∃ x : ℝ, A.eval x = 0 := by
  have hdeg : A.degree ≠ 0 := by
    intro h
    exact hd (by simp [natDegree, h])
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ A hdeg
  have him : z.im = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hu z h hz) (le_of_not_gt fun h => ?_)
    apply hu (Complex.conjAe z) (by simpa using h)
    rw [aeval_algHom_apply, hz, map_zero]
  have hr : algebraMap ℝ ℂ z.re = z := Complex.ext rfl (by simp [him])
  refine ⟨z.re, ?_⟩
  rw [← hr, aeval_algebraMap_apply] at hz
  simpa using hz

/-- Factor a positive stable slice into linear terms normalized at zero.
For a constant polynomial the product is empty. -/
theorem stable_positive_factors (A : Polynomial ℝ) (h0 : 0 < A.coeff 0)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 < A.eval t)
    (hu : ∀ z : ℂ, 0 < z.im → aeval z A ≠ 0) :
    ∃ n : ℕ, ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
      ∀ v : ℝ, A.eval v = A.coeff 0 * ∏ j, (1 + r j * v) := by
  induction A using WellFounded.induction (measure (fun p : Polynomial ℝ => p.natDegree)).wf with
  | h A ih =>
    by_cases hd : A.natDegree = 0
    · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun v => ?_⟩
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
      simp
    obtain ⟨x, hx⟩ := exists_real_root_of_stable A hd hu
    have hneg : x < 0 := lt_of_not_ge fun h => (hp x h).ne' hx
    obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot x from hx)
    have hne : B ≠ 0 := by
      intro h
      simp [hB, h] at h0
    have hlt : B.natDegree < A.natDegree := by
      rw [hB, natDegree_mul (X_sub_C_ne_zero x) hne, natDegree_X_sub_C]
      omega
    have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < B.eval t := by
      have h := hp t ht
      rw [hB, eval_mul, eval_sub, eval_X, eval_C] at h
      exact pos_of_mul_pos_right h (sub_nonneg.mpr (hneg.le.trans ht))
    have hstable (z : ℂ) (hz : 0 < z.im) : aeval z B ≠ 0 := by
      intro h
      apply hu z hz
      rw [hB, map_mul, h, mul_zero]
    have hcoeff : A.coeff 0 = -x * B.coeff 0 := by
      rw [hB, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, neg_mul]
    have hb0 : 0 < B.coeff 0 := by
      rw [hcoeff] at h0
      exact pos_of_mul_pos_right h0 (neg_nonneg.mpr hneg.le)
    obtain ⟨n, r, hr, heval⟩ := ih B hlt hb0 hpos hstable
    refine ⟨n + 1, Fin.cons (-x)⁻¹ r, ?_, fun v => ?_⟩
    · exact Fin.cases (by simpa using (inv_nonneg.mpr (neg_nonneg.mpr hneg.le)))
        (fun j => by simpa using hr j)
    · rw [hcoeff, hB, eval_mul, eval_sub, eval_X, eval_C, heval, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      field_simp [hneg.ne]
      ring

end PachSelection
