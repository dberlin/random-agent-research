module

public import PachAffine

/-! A common positive ray for simultaneous replacements in shifted simplex cells. -/

public section

namespace PachSelection

open Matrix Finset

variable {ι κ η τ : Type*} [Fintype ι]

private theorem row_abs_le {A : Matrix ι ι ℝ} {a : ℝ}
    (h : ∀ i j, |A i j| ≤ a) (x : ι → ℝ) (i : ι) :
    |(A *ᵥ x) i| ≤ a * ∑ j, |x j| := by
  change |∑ j, A i j * x j| ≤ _
  rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

private theorem col_bound {A : Matrix ι ι ℝ} {a : ℝ}
    (h : ∀ i j, |A i j| ≤ a) (x : ι → ℝ) :
    ∑ i, |(A *ᵥ x) i| ≤ Fintype.card ι * a * ∑ j, |x j| := by
  have h' := sum_le_sum (s := univ) (fun i _ => row_abs_le h x i)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h'

variable [DecidableEq ι]

/-- Bound the original vector by the shifted vector without a smallness
assumption on the shift itself: the *square* is the contraction. -/
theorem shift_l1_bound {S : Matrix ι ι ℝ} {a c : ℝ}
    (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S * S) i j| ≤ c)
    (hc : Fintype.card ι * c < 1) (x : ι → ℝ) :
    ∑ j, |x j| ≤ ((1 + Fintype.card ι * a) / (1 - Fintype.card ι * c)) *
      ∑ j, |((1 + S) *ᵥ x) j| := by
  let m := (1 + S) *ᵥ x
  have he : x = m - S *ᵥ m + (S * S) *ᵥ x := by
    simp only [m, add_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have hi (i : ι) : |x i| ≤ |m i| + |(S *ᵥ m) i| + |((S * S) *ᵥ x) i| := by
    have hh := congrFun he i
    rw [Pi.add_apply, Pi.sub_apply] at hh
    rw [hh]
    exact (abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)
  have ht := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, sum_add_distrib] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hc)]
  change _ ≤ _ * ∑ j, |m j|
  linarith [col_bound hs m, col_bound hss x]

variable [Nonempty ι]

/-- A nonzero vector sent to the positive orthant by the replacement matrix
pairs strictly positively with the sum of the shifted reference rows. -/
theorem shift_sum_pos {S Y : Matrix ι ι ℝ} {a b c : ℝ}
    (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S * S) i j| ≤ c)
    (hy : ∀ i j, Y i j ≤ b) (hys : ∀ i j, |(Y * S) i j| ≤ c)
    (hrow : ∀ i, 0 ≤ ∑ j, Y i j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : Fintype.card ι * c < 1)
    (hgap : Fintype.card ι * b + 2 * Fintype.card ι * c *
      ((1 + Fintype.card ι * a) / (1 - Fintype.card ι * c)) < 1)
    {x : ι → ℝ} (hx : x ≠ 0) (hpos : ∀ i, 0 ≤ ((1 + S + Y) *ᵥ x) i) :
    0 < ∑ j, ((1 + S) *ᵥ x) j := by
  let m := (1 + S) *ᵥ x
  let C : ℝ := (1 + Fintype.card ι * a) / (1 - Fintype.card ι * c)
  let d : ℝ := Fintype.card ι
  have hC : 0 ≤ C := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    have ha := (abs_nonneg _).trans (hs j j)
    exact div_nonneg (by positivity) (sub_pos.mpr hsmall).le
  have hx1 : 0 < ∑ j, |x j| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨j, mem_univ _, abs_pos.mpr hj⟩
  have hnorm : ∑ j, |x j| ≤ C * ∑ j, |m j| := shift_l1_bound hs hss hsmall x
  change 0 < ∑ j, m j
  by_contra! hsum
  obtain ⟨i, _, hmin⟩ := exists_min_image univ m univ_nonempty
  have hmi : m i < 0 := by
    by_contra! h
    have hm : ∑ j, |m j| = ∑ j, m j :=
      sum_congr rfl fun j hj => abs_of_nonneg (h.trans (hmin j hj))
    rw [hm] at hnorm
    exact (hx1.trans_le hnorm).not_ge (mul_nonpos_of_nonneg_of_nonpos hC hsum)
  have hmabs : ∑ j, |m j| ≤ -(2*d*m i) := by
    have ht : ∑ j, |m j| ≤ ∑ j, (m j - 2*m i) := by
      refine sum_le_sum fun j hj => abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hmin j hj]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at ht
    dsimp [d]
    linarith
  have hYm : (Y *ᵥ m) i ≤ -(d*b*m i) := by
    have ht : ∑ j, Y i j * m j ≤ ∑ j, (b * (m j - m i) + Y i j * m i) := by
      refine sum_le_sum fun j hj => ?_
      linarith [mul_le_mul_of_nonneg_right (hy i j) (sub_nonneg.mpr (hmin j hj))]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul] at ht
    change (∑ j, Y i j * m j) ≤ _
    dsimp [d]
    linarith [mul_nonpos_of_nonneg_of_nonpos (hrow i) hmi.le,
      mul_nonpos_of_nonneg_of_nonpos hb hsum]
  have herr := (abs_le.mp (row_abs_le hys x i)).1
  have heq : (Y *ᵥ m) i = (Y *ᵥ x) i + ((Y * S) *ᵥ x) i := by
    simp only [m, add_mulVec, one_mulVec, mulVec_add, mulVec_mulVec, Pi.add_apply]
  have hi : 0 ≤ m i + (Y *ᵥ x) i := by
    simpa only [m, add_mulVec, Pi.add_apply] using hpos i
  have he := mul_le_mul_of_nonneg_left (hnorm.trans
    (mul_le_mul_of_nonneg_left hmabs hC)) hc
  change d*b + 2*d*c*C < 1 at hgap
  linarith [mul_lt_mul_of_neg_right hgap hmi]

/-- A single reference sum works for the full product of shifted row cells.
The replacement matrix may depend on the whole transversal. -/
theorem shifted_positive_ray (S : Matrix ι ι ℝ) (Y : τ → Matrix ι ι ℝ)
    (D : Matrix ι η ℝ) {a b c : ℝ}
    (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S * S) i j| ≤ c)
    (hy : ∀ t i j, Y t i j ≤ b) (hys : ∀ t i j, |(Y t * S) i j| ≤ c)
    (hrow : ∀ t i, 0 ≤ ∑ j, Y t i j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : Fintype.card ι * c < 1)
    (hgap : Fintype.card ι * b + 2 * Fintype.card ι * c *
      ((1 + Fintype.card ι * a) / (1 - Fintype.card ι * c)) < 1) :
    ∀ t, ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      w ᵥ* ((1 + S + Y t) * D) = 1 ᵥ* ((1 + S) * D) := by
  intro t
  let A := 1 + S + Y t
  have hp := @shift_sum_pos ι _ _ _ S (Y t) a b c hs hss (hy t) (hys t)
    (hrow t) hb hc hsmall hgap
  have hu : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective A.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change A *ᵥ x = 0 at hx
    by_contra hn
    have h1 := hp hn (fun i => le_of_eq (congrFun hx i).symm)
    have h2 := hp (neg_ne_zero.mpr hn) (by
      change ∀ i, 0 ≤ (A *ᵥ (-x)) i
      rw [mulVec_neg, hx, neg_zero]
      exact fun _ => le_rfl)
    rw [mulVec_neg] at h2
    simp only [Pi.neg_apply, sum_neg_distrib] at h2
    linarith
  obtain ⟨w, hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (1 ᵥ* (1 + S))
  change w ᵥ* A = 1 ᵥ* (1 + S) at hw
  refine ⟨w, ?_, by change w ᵥ* (A * D) = _; rw [← vecMul_vecMul, hw, vecMul_vecMul]⟩
  intro i
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (Pi.single i 1)
  change A *ᵥ x = Pi.single i 1 at hx
  have hn : x ≠ 0 := by
    rintro rfl
    simpa using congrFun hx i
  have h := hp hn (by
    change ∀ j, 0 ≤ (A *ᵥ x) j
    rw [hx]
    intro j
    simp [Pi.single_apply]; split <;> norm_num)
  have he : w i = ∑ j, ((1 + S) *ᵥ x) j := by
    calc
      w i = w ⬝ᵥ (Pi.single i 1) := by simp
      _ = w ⬝ᵥ (A *ᵥ x) := by rw [hx]
      _ = (w ᵥ* A) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (1 : ι → ℝ) ⬝ᵥ ((1 + S) *ᵥ x) := by rw [hw, dotProduct_mulVec]
      _ = _ := by simp [dotProduct]
  exact he.symm ▸ h

/-- Apply the shifted cells directly to positively rescaled affine lifts. -/
theorem commonPoint_of_shifted_cells [Nonempty τ]
    (p : τ → ι → κ → ℝ) (T : (Option κ → ℝ) ≃ₗ[ℝ] (η → ℝ))
    (S : Matrix ι ι ℝ) (Y : τ → Matrix ι ι ℝ) (D : Matrix ι η ℝ)
    (hR : ∀ t i, ∃ r : ℝ, 0 < r ∧
      ((1 + S + Y t) * D : Matrix ι η ℝ) i = r • T (affineLift (p t i)))
    {a b c : ℝ} (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S * S) i j| ≤ c)
    (hy : ∀ t i j, Y t i j ≤ b) (hys : ∀ t i j, |(Y t * S) i j| ≤ c)
    (hrow : ∀ t i, 0 ≤ ∑ j, Y t i j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : Fintype.card ι * c < 1)
    (hgap : Fintype.card ι * b + 2 * Fintype.card ι * c *
      ((1 + Fintype.card ι * a) / (1 - Fintype.card ι * c)) < 1) :
    ∃ q : κ → ℝ, ∀ t, q ∈ convexHull ℝ (Set.range (p t)) :=
  commonConvexHull_of_commonPositiveRay p T (R := fun t => (1 + S + Y t) * D) hR
    (shifted_positive_ray S Y D hs hss hy hys hrow hb hc hsmall hgap)

end PachSelection
