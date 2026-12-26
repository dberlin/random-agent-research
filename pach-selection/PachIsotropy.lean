module

public import Mathlib

/-! The trace and determinant comparison in the isotropic normalization of Theorem 2′. -/

@[expose] public section

open Matrix

namespace PachSelection

variable {ι : Type*} [Fintype ι]

/-- The tangent bound for `log` at one is strict at every other argument. -/
private theorem prod_le_one_of_sum_eq_card {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = Fintype.card ι) :
    (∏ i, x i) ≤ 1 ∧ ((∏ i, x i) = 1 ↔ ∀ i, x i = 1) := by
  by_cases he : ∀ i, x i = 1
  · simp [he]
  obtain ⟨j, hj⟩ := not_forall.mp he
  have hlt : (∏ i, x i) < 1 := by
    apply (Real.log_lt_log_iff (Finset.prod_pos fun i _ => hx i) zero_lt_one).mp
    rw [Real.log_prod (fun i _ => (hx i).ne'), Real.log_one]
    calc
      ∑ i, Real.log (x i) < ∑ i, (x i - 1) := Finset.sum_lt_sum
        (fun i _ => Real.log_le_sub_one_of_pos (hx i))
        ⟨j, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (hx j) hj⟩
      _ = 0 := by simp [Finset.sum_sub_distrib, hsum]
  exact ⟨hlt.le, iff_of_false hlt.ne he⟩

variable [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- A positive definite matrix of mean eigenvalue one has determinant at most
one, with equality only at the identity. -/
theorem det_le_one_of_trace_eq_card (hS : S.PosDef) (htr : S.trace = Fintype.card ι) :
    S.det ≤ 1 ∧ (S.det = 1 ↔ S = 1) := by
  have hsum : ∑ i, hS.isHermitian.eigenvalues i = Fintype.card ι :=
    hS.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr
  have hdet : S.det = ∏ i, hS.isHermitian.eigenvalues i :=
    hS.isHermitian.det_eq_prod_eigenvalues
  obtain ⟨hle, heq⟩ := prod_le_one_of_sum_eq_card hS.eigenvalues_pos hsum
  refine ⟨hdet.trans_le hle, fun h => ?_, fun h => by rw [h, det_one]⟩
  have he := heq.mp (hdet.symm.trans h)
  have hd : diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) = (1 : Matrix ι ι ℝ) := by
    rw [funext he]
    exact diagonal_one
  rw [hS.isHermitian.spectral_theorem, hd, map_one]

open scoped MatrixOrder in
/-- Even for a singular color moment, the normalizing trace is strictly positive. -/
theorem normalization_trace_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (htr : A.trace = 1) (hS : S.PosDef) : 0 < (A * S⁻¹).trace := by
  obtain ⟨B, hB, hfac⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hS.inv.isStrictlyPositive
  rw [hfac, trace_mul_cycle', ← Matrix.mul_assoc, star_eq_conjTranspose]
  have hconj := hA.mul_mul_conjTranspose_same B
  refine lt_of_le_of_ne hconj.trace_nonneg fun h => ?_
  have hzero := hconj.trace_eq_zero_iff.mp h.symm
  rw [← star_eq_conjTranspose, hB.star.mul_left_eq_zero, hB.mul_right_eq_zero] at hzero
  simp [hzero] at htr

/-- The color normalizers sum to the dimension by linearity of trace. -/
theorem sum_normalization_trace (A : ι → Matrix ι ι ℝ) (hsum : S = ∑ i, A i)
    (hS : S.PosDef) : ∑ i, (A i * S⁻¹).trace = Fintype.card ι := by
  rw [← trace_sum, ← Finset.sum_mul, ← hsum,
    mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), trace_one]

/-- At a maximizer the normalization cannot increase the objective. The two
mean-one product bounds must then both be equalities, forcing isotropy. -/
theorem isotropy_of_normalization_max (A : ι → Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) (htr : ∀ i, (A i).trace = 1)
    (hsum : S = ∑ i, A i) (hS : S.PosDef)
    (hmax : S.det⁻¹ / (∏ i, (A i * S⁻¹).trace) ≤ 1) : S = 1 := by
  have htrace : S.trace = Fintype.card ι := by simp [hsum, trace_sum, htr]
  have ht (i : ι) := normalization_trace_pos (hA i) (htr i) hS
  have hprod := (prod_le_one_of_sum_eq_card ht (sum_normalization_trace A hsum hS)).1
  have hpos := Finset.prod_pos (s := Finset.univ) fun i _ => ht i
  rw [div_le_iff₀ hpos, one_mul] at hmax
  obtain ⟨hle, heq⟩ := det_le_one_of_trace_eq_card hS htrace
  exact heq.mp (le_antisymm hle ((inv_le_one₀ hS.det_pos).mp (hmax.trans hprod)))

end PachSelection

end
