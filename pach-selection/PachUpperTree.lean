module

public import PachRate

@[expose] public section

namespace PachSelection

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The outgoing Laplacian plus the projection onto constant vectors. -/
noncomputable def treeMatrix (t : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => ∑ j, t i j) - t + Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)

namespace Tree

-- Choosing the diagonal means taking the root row, not a loop.
private noncomputable def edge (i j : ι) : ι → ℝ := fun k =>
  ((if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0)) +
    if i = j then (Fintype.card ι : ℝ)⁻¹ else 0

private noncomputable def choices (f : ι → ι) : Matrix ι ι ℝ :=
  Matrix.of (fun i => edge i (f i))

private theorem choices_apply (f : ι → ι) (x : ι → ℝ) (i : ι) :
    (choices f *ᵥ x) i = x i - x (f i) +
      (if i = f i then (Fintype.card ι : ℝ)⁻¹ else 0) * ∑ j, x j := by
  simp [mulVec_apply, dotProduct, choices, edge, add_mul, sub_mul, ite_mul,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]

-- A maximum principle along the segment from the identity to each choice matrix.
private theorem kernel_sum_pos (f : ι → ι) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (x : ι → ℝ) (hx : x ≠ 0)
    (h : ((1 - s) • (1 : Matrix ι ι ℝ) + s • choices f) *ᵥ x = 0) :
    0 < ∑ j, x j := by
  by_contra! hn
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨i, _, hi⟩ := exists_min_image univ x ⟨a, mem_univ _⟩
  have hmin : 0 ≤ x i := by
    by_contra! hneg
    have hh := congrFun h i
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, choices_apply, Pi.zero_apply] at hh
    have hc : 0 ≤ (if i = f i then (Fintype.card ι : ℝ)⁻¹ else 0) := by
      split <;> positivity
    have hle := add_nonpos (sub_nonpos.mpr (hi (f i) (mem_univ _)))
      (mul_nonpos_of_nonneg_of_nonpos hc hn)
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hs') hneg)
      (mul_nonpos_of_nonneg_of_nonpos hs hle)).ne hh
  have hnn (j : ι) := hmin.trans (hi j (mem_univ _))
  exact hn.not_gt (sum_pos' (fun j _ => hnn j) ⟨a, mem_univ _, (hnn a).lt_of_ne ha.symm⟩)

private theorem coeff_nonneg (f : ι → ι) : 0 ≤ (choices f).det := by
  let A (s : ℝ) := (1 - s) • (1 : Matrix ι ι ℝ) + s • choices f
  have hA : Continuous A := by unfold A; fun_prop
  by_contra! hn
  have h1 : (A 1).det < 0 := by simpa [A] using hn
  have h0 : 0 ≤ (A 0).det := by simp [A]
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hA.matrix_det.continuousOn (show 0 ∈ Set.Icc (A 1).det (A 0).det from ⟨h1.le, h0⟩)
  have hlt := hs'.lt_of_ne (by rintro rfl; exact h1.ne he)
  obtain ⟨x, hx, hv⟩ := exists_mulVec_eq_zero_iff.mpr he
  have hp := kernel_sum_pos f hs hlt x hx hv
  have hm := kernel_sum_pos f hs hlt (-x) (neg_ne_zero.mpr hx) (by
    rw [mulVec_neg, hv, neg_zero])
  simp only [Pi.neg_apply, sum_neg_distrib] at hm
  exact hp.not_ge (neg_pos.mp hm).le

private noncomputable def assemble (w : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i => ∑ j, w i j • edge i j)

private theorem assemble_apply (w : ι → ι → ℝ) (i k : ι) :
    assemble w i k = (if i = k then ∑ j, w i j else 0) - w i k +
      w i i * (Fintype.card ι : ℝ)⁻¹ := by
  simp [assemble, edge, mul_add, mul_sub, mul_ite, sum_add_distrib, sum_sub_distrib,
    sum_ite_irrel]

private theorem expansion (w : ι → ι → ℝ) :
    (assemble w).det = ∑ f : ι → ι, (∏ i, w i (f i)) * (choices f).det := by
  let D := (detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap
  change D (fun i => ∑ j, w i j • edge i j) = _
  rw [D.map_sum (α := fun _ => ι) (fun i j => w i j • edge i j)]
  apply sum_congr rfl
  intro f _
  exact det_mul_column (fun i => w i (f i)) (choices f)

private noncomputable def base (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  assemble (fun _ _ => 1)

private theorem base_apply (i k : ι) :
    base ι i k = (if i = k then (Fintype.card ι : ℝ) else 0) +
      ((Fintype.card ι : ℝ)⁻¹ - 1) := by
  simp [base, assemble_apply]
  ring

/-- Total mass by evaluation at unit weights, using the rank-one determinant lemma. -/
private theorem base_det (hd : 0 < Fintype.card ι) :
    (base ι).det = (Fintype.card ι : ℝ) ^ (Fintype.card ι - 1) := by
  let d := (Fintype.card ι : ℝ)
  have h : d ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let u : ι → ℝ := fun _ => (d⁻¹ - 1) / d
  let v : ι → ℝ := fun _ => 1
  have he : base ι = d • (1 + vecMulVec u v) := by
    ext i k
    rw [base_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
      vecMulVec_apply]
    change (if i = k then d else 0) + (d⁻¹ - 1) =
      d * ((if i = k then 1 else 0) + (d⁻¹ - 1) / d * 1)
    rw [mul_one, mul_add, mul_div_cancel₀ _ h]
    simp [mul_ite]
  have hdv : 1 + v ⬝ᵥ u = d⁻¹ := by
    simp only [dotProduct, u, v, one_mul, sum_const, card_univ, nsmul_eq_mul]
    change 1 + d * ((d⁻¹ - 1) / d) = _
    rw [mul_div_cancel₀ _ h]
    ring
  have hp : d ^ Fintype.card ι = d ^ (Fintype.card ι - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [he, det_smul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    hdv, hp, mul_assoc, mul_inv_cancel₀ h, mul_one]

-- Replace just one row of weights by v. When v i = 0, the resulting row
-- has sum zero, so dividing it by d gives its coordinates in the base rows.
private theorem row_mass (hd : 0 < Fintype.card ι) (i : ι) (v : ι → ℝ) (hv : v i = 0) :
    (∑ f : ι → ι, v (f i) * (choices f).det) =
      ((∑ j, v j) / Fintype.card ι) * (base ι).det := by
  let w (a b : ι) := if a = i then v b else 1
  let d := (Fintype.card ι : ℝ)
  have h : d ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let c (j : ι) := ((if i = j then ∑ b, v b else 0) - v j) / d
  have hc : ∑ j, c j = 0 := by
    simp [c, ← sum_div, sum_sub_distrib]
  have he : assemble w = (base ι).updateRow i (∑ j, c j • base ι j) := by
    ext a b
    rw [updateRow_apply]
    by_cases ha : a = i
    · subst a
      rw [ite_eq_left rfl, assemble_apply]
      simp only [w, ite_true, hv, zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        base_apply, mul_add, sum_add_distrib]
      rw [← sum_mul, hc, zero_mul, add_zero]
      simp only [mul_ite, mul_zero, Fintype.sum_ite_eq']
      exact (div_mul_cancel₀ _ h).symm
    · simp [ha, w, base, assemble, Matrix.of_apply]
  have hf (f : ι → ι) : (∏ a, w a (f a)) = v (f i) := by
    simp [w]
  rw [show (∑ f : ι → ι, v (f i) * (choices f).det) = (assemble w).det by
        rw [expansion]; simp only [hf], he, det_updateRow_sum, smul_eq_mul]
  simp [c, hv, d]

-- The supporting line of exp at the mean log weight gives weighted AM–GM.
private theorem lower (hd : 0 < Fintype.card ι) (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 < w i j) (hdiag : ∀ i, w i i = 1) :
    (base ι).det * exp ((∑ i, ∑ j, log (w i j)) / Fintype.card ι) ≤ (assemble w).det := by
  let m := (∑ i, ∑ j, log (w i j)) / Fintype.card ι
  let x (f : ι → ι) := ∑ i, log (w i (f i))
  have hmass : (∑ f : ι → ι, (choices f).det) = (base ι).det := by
    rw [base, expansion]
    simp
  have hmean : (∑ f : ι → ι, x f * (choices f).det) = m * (base ι).det := by
    simp only [x, sum_mul]
    rw [sum_comm]
    simp only [m, sum_div, sum_mul]
    apply sum_congr rfl
    intro i _
    simpa only [sum_div, sum_mul] using
      row_mass hd i (fun j => log (w i j)) (by simp [hdiag])
  have he : (∑ f : ι → ι, (x f - m + 1) * (choices f).det) = (base ι).det := by
    simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      hmass, hmean, sub_self, zero_add]
  rw [← he, sum_mul, expansion]
  apply sum_le_sum
  intro f _
  have ht := (le_div_iff₀ (exp_pos m)).mp
    (show x f - m + 1 ≤ exp (x f) / exp m by
      rw [← exp_sub]; exact add_one_le_exp _)
  have hexp : exp (x f) = ∏ i, w i (f i) := by
    simp [x, exp_sum, exp_log (hw _ _)]
  rw [hexp] at ht
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (coeff_nonneg f)

private theorem assemble_eq (t : Matrix ι ι ℝ) :
    assemble (fun i j => if i = j then 1 else t i j) = treeMatrix t := by
  ext i k
  rw [assemble_apply, treeMatrix, Matrix.add_apply, Matrix.sub_apply, diagonal_apply,
    Matrix.of_apply, ite_eq_left rfl, one_mul]
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      ← add_sum_erase univ (fun j => if i = j then (1 : ℝ) else t i j) (mem_univ i),
      ← add_sum_erase univ (t i) (mem_univ i), ite_eq_left rfl]
    have he : (∑ j ∈ univ.erase i, if i = j then (1 : ℝ) else t i j) =
        ∑ j ∈ univ.erase i, t i j :=
      sum_congr rfl (fun _ hj => ite_eq_right (mem_erase.mp hj).1.symm)
    rw [he]
    ring
  · simp [h]

end Tree

open PachSelection.Tree in
/-- Directed tree inequality of Lemma 6. The diagonal of `t` is immaterial. -/
theorem tree_det_bound (t : Matrix ι ι ℝ) (hd : 0 < Fintype.card ι)
    (ht : ∀ i j, i ≠ j → 0 < t i j) :
    ((Fintype.card ι : ℝ) ^ (Fintype.card ι - 1)) ^ Fintype.card ι *
      (∏ i, ∏ j ∈ univ.erase i, t i j) ≤ |(treeMatrix t).det| ^ Fintype.card ι := by
  let w (i j : ι) := if i = j then (1 : ℝ) else t i j
  have hw (i j : ι) : 0 < w i j := by
    unfold w
    split
    · exact one_pos
    · exact ht _ _ ‹_›
  have hw1 (i : ι) : w i i = 1 := ite_eq_left rfl
  have h := lower hd w hw hw1
  rw [base_det hd, show assemble w = treeMatrix t from assemble_eq t] at h
  have hp := pow_le_pow_left₀ (by positivity) (h.trans (le_abs_self _)) (Fintype.card ι)
  rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hd.ne'), exp_sum] at hp
  refine le_trans (le_of_eq ?_) hp
  congr 1
  apply prod_congr rfl
  intro i _
  rw [exp_sum, ← mul_prod_erase univ _ (mem_univ i), hw1, log_one, exp_zero, one_mul]
  apply prod_congr rfl
  intro j hj
  rw [exp_log (hw i j)]
  exact (ite_eq_right (mem_erase.mp hj).1.symm).symm

end PachSelection
