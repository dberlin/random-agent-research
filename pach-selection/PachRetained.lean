module

public import PachOrderedGram

/-! # Recovering a large Gram minor from a transversal of the enlarged bodies -/

@[expose] public section
namespace PachSelection

open Matrix Finset Real WithLp Metric
open scoped Pointwise

variable {d : ℕ} {x : ℝ} {K : Fin d → Set (EuclideanSpace ℝ (Fin d))}

/-- One step of the multilinear expansion. The larger of two weighted
    determinants pays for both terms, at cost `1 + exp (-x/2)`. -/
theorem enlarged_row_choice (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (hi : toLp 2 (A i) ∈ K i + closedBall 0 (exp (-x))) :
    (∃ y ∈ K i, |A.det| ≤ (1 + exp (-x / 2)) * |(A.updateRow i y.ofLp).det|) ∨
    (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ 1 ∧
      |A.det| ≤ (1 + exp (-x / 2)) * exp (-x / 2) * |(A.updateRow i z.ofLp).det|) := by
  obtain ⟨y, hy, w, hw, hsum⟩ := hi
  rw [mem_closedBall, dist_zero_right] at hw
  let z := exp x • w
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (by rw [← exp_add, add_neg_cancel, exp_zero])
  have he : y.ofLp + exp (-x) • z.ofLp = A i := by
    have hz' : exp (-x) • z = w := by
      rw [show z = _ from rfl, ← mul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    rw [← hz'] at hsum
    exact congrArg ofLp hsum
  have hdet : A.det = (A.updateRow i y.ofLp).det + exp (-x) * (A.updateRow i z.ofLp).det := by
    rw [← det_updateRow_smul, ← det_updateRow_add, he, updateRow_eq_self]
  have h := (congrArg abs hdet).trans_le (abs_add_le _ _)
  rw [abs_mul, abs_of_pos (exp_pos _), show exp (-x) = exp (-x / 2) * exp (-x / 2) by
    rw [← exp_add]; congr 1; ring] at h
  rcases le_total (exp (-x / 2) * |(A.updateRow i z.ofLp).det|) |(A.updateRow i y.ofLp).det| with h₁ | h₁
  · exact Or.inl ⟨y, hy, by linarith only [h, mul_le_mul_of_nonneg_left h₁ (exp_pos (-x / 2)).le]⟩
  · exact Or.inr ⟨z, hz, by linarith only [h, h₁]⟩

/-- Expand the rows successively, retaining only one branch at each step. -/
theorem enlarged_minor_step (X : Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i, toLp 2 (X i) ∈ K i + closedBall 0 (exp (-x))) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ), I ⊆ S ∧
      (∀ i ∈ I, toLp 2 (A i) ∈ K i) ∧ (∀ i ∈ S \ I, ‖toLp 2 (A i)‖ ≤ 1) ∧
      (∀ i ∉ S, A i = X i) ∧ |X.det| ≤
        (1 + exp (-x / 2)) ^ S.card * exp (-x / 2) ^ (S.card - I.card) * |A.det| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, X, by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨I, A, hi, hk, hu, he, hdet⟩ := ih
    have hi' : i ∉ I := fun h => fresh (hi h)
    have hrow := hX i
    rw [← he i fresh] at hrow
    rcases enlarged_row_choice A i hrow with ⟨y, hy, h⟩ | ⟨z, hz, h⟩
    · refine ⟨insert i I, A.updateRow i y.ofLp, insert_subset_insert i hi, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rwa [updateRow_self, toLp_ofLp]
        rw [updateRow_ne (show j ≠ i from fun e => hi' (e ▸ hj))]
        exact hk j hj
      · intro j hj
        obtain ⟨hj, hnot⟩ := mem_sdiff.mp hj
        have hne : j ≠ i := fun e => hnot (mem_insert.mpr (Or.inl e))
        rw [updateRow_ne hne]
        exact hu j (mem_sdiff.mpr ⟨(mem_insert.mp hj).resolve_left hne,
          fun h => hnot (mem_insert_of_mem h)⟩)
      · intro j hj
        rw [mem_insert, not_or] at hj
        exact (updateRow_ne hj.1).trans (he j hj.2)
      · rw [card_insert_of_notMem fresh, card_insert_of_notMem hi', Nat.add_sub_add_right, pow_succ]
        exact hdet.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring)))
    · refine ⟨I, A.updateRow i z.ofLp, hi.trans (subset_insert _ _), ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [updateRow_ne (show j ≠ i from fun e => hi' (e ▸ hj))]
        exact hk j hj
      · intro j hj
        obtain ⟨hj, hnot⟩ := mem_sdiff.mp hj
        rcases mem_insert.mp hj with rfl | hj
        · rwa [updateRow_self, toLp_ofLp]
        rw [updateRow_ne (show j ≠ i from fun e => fresh (e ▸ hj))]
        exact hu j (mem_sdiff.mpr ⟨hj, hnot⟩)
      · intro j hj
        rw [mem_insert, not_or] at hj
        exact (updateRow_ne hj.1).trans (he j hj.2)
      · have hcard := card_le_card hi
        rw [card_insert_of_notMem fresh, show S.card + 1 - I.card = S.card - I.card + 1 by omega,
          pow_succ, pow_succ]
        exact hdet.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring)))

theorem rowGram_univ_det (A : Matrix (Fin d) (Fin d) ℝ) :
    (rowGram (fun i => A i) univ).det = A.det ^ 2 := by
  let e : (univ : Finset (Fin d)) ≃ Fin d :=
    ⟨Subtype.val, fun i => ⟨i, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  change ((A * Aᵀ).submatrix e e).det = _
  rw [det_submatrix_equiv_self, det_mul, det_transpose, sq]

/-- The exact Gram estimate needed for `forced_determinant_bound`. No
    enlargement is charged on a row retained in the minor. -/
theorem exists_retained_gram (hn : ∀ i, (K i).Nonempty)
    (X : Matrix (Fin d) (Fin d) ℝ) (hX : ∀ i, toLp 2 (X i) ∈ K i + closedBall 0 (exp (-x)))
    {F g : ℝ} (hdet : exp (F + g) ≤ |X.det|) :
    ∃ (I : Finset (Fin d)) (v : Fin d → Fin d → ℝ), (∀ i, toLp 2 (v i) ∈ K i) ∧
      exp (2 * F + 2 * g + (d - I.card : ℕ) * x) ≤
        (rowGram v I).det * (1 + exp (-x / 2)) ^ (2 * d) := by
  obtain ⟨I, A, hi, hk, hu, _, h⟩ := enlarged_minor_step X hX univ
  rw [card_univ, Fintype.card_fin] at h
  choose r hr using hn
  let v := fun i => if i ∈ I then A i else (r i).ofLp
  refine ⟨I, v, fun i => ?_, ?_⟩
  · by_cases hmem : i ∈ I
    · simpa only [v, ite_eq_left hmem] using hk i hmem
    · simpa only [v, ite_eq_right hmem, toLp_ofLp] using hr i
  have he : rowGram v I = rowGram (fun i => A i) I := by
    ext i j
    change v i ⬝ᵥ v j = A i ⬝ᵥ A j
    simp only [v, ite_eq_left i.property, ite_eq_left j.property]
  have hdel := rowGram_det_le_of_subset (v := fun i => A i) hi hu
  rw [rowGram_univ_det] at hdel
  rw [he]
  have hsq := pow_le_pow_left₀ (exp_pos _).le (hdet.trans h) 2
  rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← pow_mul, mul_comm d 2, ← exp_nat_mul,
    ← exp_nat_mul] at hsq
  let n := d - I.card
  apply le_of_mul_le_mul_left _ (exp_pos ((↑(n * 2) : ℝ) * (-x / 2)))
  rw [← exp_add, show (↑(n * 2) : ℝ) * (-x / 2) + (2 * F + 2 * g + (d - I.card : ℕ) * x) =
    (↑(2 : ℕ) : ℝ) * (F + g) by unfold n; push_cast; ring]
  refine hsq.trans ?_
  rw [mul_comm _ (exp _), mul_assoc, mul_comm _ (A.det ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdel (by positivity)) (exp_pos _).le

end PachSelection
