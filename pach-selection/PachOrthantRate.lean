module

public import PachPlackett

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B C : ArrayOn ι} {d : ℝ}

lemma diag_symm (A : ArrayOn ι) (I : Finset ι) :
    ∀ i ∈ I, ∀ j ∈ I, diag A i j = diag A j i := by
  intro i _ j _
  by_cases h : i = j
  · subst j; rfl
  · simp [diag, h, Ne.symm h]

lemma edgeSum_bound (hf : ∀ i ∈ I, ∀ j ∈ I, factor I C i j ≤ 2) :
    |edgeSum I (diag A) A C| ≤ 2 * cost I A := by
  unfold edgeSum cost
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_of_nonneg (factor_nonneg _ _ _ _)]
  by_cases h : i = j
  · subst j
    simp [diag]
  · simp only [diag, residual, ite_eq_right h, sub_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hf i hi j hj) (abs_nonneg _)

/-- Uniform relative error, proved by strict induction on the set of free
coordinates. The Schur-complement estimate makes the very same `d` available
to the induction hypothesis. -/
theorem ratio_close (hP : Plackett ι) (hd : d ≤ 1/100)
    (hs : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i) (ha : cost I A ≤ d) :
    |ratio I A - 1| ≤ 2*d := by
  induction I using Finset.strongInductionOn generalizing A with
  | _ I ih =>
    have hd₀ := (cost_nonneg I A).trans ha
    have hd₁ : d < 1 := by linarith
    have hdg := (cost_diag I A).trans ha
    have h₀ := positive_of_cost (diag_symm A I) (hdg.trans_lt hd₁)
    have h₁ := positive_of_cost hs (ha.trans_lt hd₁)
    obtain ⟨t, ht, he⟩ := plackett_mvt hP h₀ h₁ (by simp [diag])
    let C := segment (diag A) A t
    have hc : cost I C ≤ d := cost_segment hdg ha (Set.Ioo_subset_Icc_self ht)
    have hf (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) : factor I C i j ≤ 2 := by
      rw [factor]
      split_ifs with h
      · norm_num
      have hrest : rest I i j ⊂ I := (ssubset_iff_of_subset (rest_subset I i j)).mpr
        ⟨i, hi, by simp [rest]⟩
      have hcond := ih _ hrest (conditional_symm (segment_symm (diag_symm A I) hs t) i j)
        (conditional_cost hd hc hi hj h)
      have hl := (pair_bounds hd hc hi hj h).2.1
      apply (div_le_iff₀ (by linarith : 0 < √(pairDet C i j))).mpr
      change |ratio (rest I i j) (conditional C i j) - 1| ≤ 2*d at hcond
      linarith only [(abs_le.mp hcond).2, hl, hd]
    have hdiag := ratio_diag I A fun i hi => by linarith [(diagonal_bounds ha hi).1]
    rw [hdiag] at he
    have hb : |π * (ratio I A - 1)| ≤ 2 * cost I A := he ▸ edgeSum_bound hf
    rw [abs_mul, abs_of_pos pi_pos] at hb
    have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    exact (le_mul_of_one_le_left (abs_nonneg _) hπ).trans
      (hb.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))

lemma factor_close (hP : Plackett ι) (hd : d ≤ 1/100)
    (hs : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i) (ha : cost I A ≤ d)
    (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) : |factor I A i j - 1| ≤ 4.5*d := by
  have hd₀ := (cost_nonneg I A).trans ha
  rw [factor]
  split_ifs with h
  · simp only [sub_self, abs_zero]; positivity
  have hcond := ratio_close hP hd (conditional_symm hs i j) (conditional_cost hd ha hi hj h)
  obtain ⟨_, hl, hu⟩ := pair_bounds hd ha hi hj h
  have hp : 0 < √(pairDet A i j) := by linarith
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · nlinarith only [(abs_le.mp hcond).1, hd₀,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ -(4.5*d)+1 by linarith)]
  · nlinarith only [(abs_le.mp hcond).2, hd₀, mul_le_mul_of_nonneg_right hd hd₀,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 4.5*d+1 by linarith)]

/-- Quantitative error relative to the linearized pair comparison. Both
covariances may have off-diagonal entries of either sign. -/
theorem linear_error (hP : Plackett ι) (hd : d ≤ 1/100)
    (hs : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i) (hs' : ∀ i ∈ I, ∀ j ∈ I, B i j = B j i)
    (ha : cost I A ≤ d) (hb : cost I B ≤ d) (he : ∀ i ∈ I, A i i = B i i) :
    |π * (ratio I B - ratio I A) - ∑ i ∈ I, ∑ j ∈ I, (B i j - A i j)| ≤
      4.5*d * ∑ i ∈ I, ∑ j ∈ I, |B i j - A i j| := by
  have hd₁ : d < 1 := by linarith
  obtain ⟨t, ht, ht'⟩ := plackett_mvt hP (positive_of_cost hs (ha.trans_lt hd₁))
    (positive_of_cost hs' (hb.trans_lt hd₁)) he
  have hf := factor_close hP hd (segment_symm hs hs' t)
    (cost_segment ha hb (Set.Ioo_subset_Icc_self ht))
  rw [ht', edgeSum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub_one, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i hi j hj) (abs_nonneg _)

end PachSelection.Orthant
