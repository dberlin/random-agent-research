module

public import PachPlackett

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real
variable {ι : Type} [DecidableEq ι]

lemma ratio_congr {I : Finset ι} {A B : ArrayOn ι} (he : ∀ i ∈ I, ∀ j ∈ I, A i j = B i j) :
    ratio I A = ratio I B := by
  have hb : block I A = block I B := by
    ext i j
    exact he i.val i.property j.val j.property
  unfold ratio probability kernel
  rw [hb]

lemma empty_ratio (A : ArrayOn ι) : ratio ∅ A = 1 := by
  have he : ratio ∅ A = ratio ∅ (diag A) := ratio_congr (by simp)
  exact he.trans (ratio_diag ∅ A (by simp))

lemma positive_diagonal {I : Finset ι} {A : ArrayOn ι} (ha : ∀ i ∈ I, 0 < A i i) :
    Positive I (diag A) := by
  refine ⟨?_, fun v hv => ?_⟩
  · intro i _ j _
    by_cases h : i = j
    · subst j; rfl
    · simp [diag, h, Ne.symm h]
  obtain ⟨k, hk, hv⟩ := hv
  have he : (∑ i ∈ I, ∑ j ∈ I, v i * diag A i j * v j) = ∑ i ∈ I, (v i)^2 * A i i := by
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · rw [diag, ite_eq_left (rfl : i = i)]; ring
    · intro j _ hji; simp [diag, Ne.symm hji]
  rw [he]
  exact sum_pos' (fun i hi => mul_nonneg (sq_nonneg _) (ha i hi).le)
    ⟨k,hk,mul_pos (sq_pos_of_ne_zero hv) (ha k hk)⟩

lemma derivative_arcsine {x y t : ℝ} (h : x^2 < y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => 2 * arcsin (u * x / √y)) (2*x/√(y-(t*x)^2)) t := by
  have hy : 0 < y := lt_of_le_of_lt (sq_nonneg _) h
  have hxy : 0 < y-(t*x)^2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith [ht.1,ht.2]) (sq_nonneg x)]
  have hr : (t*x / √y)^2 < 1 := by
    rw [div_pow, sq_sqrt hy.le, div_lt_one hy]
    linarith
  have hd := (hasDerivAt_arcsin (x := t*x / √y) (by intro h'; rw [h'] at hr; norm_num at hr)
    (by intro h'; rw [h'] at hr; norm_num at hr)).comp t (((hasDerivAt_id' t).mul_const x).div_const √y)
  convert hd.const_mul 2 using 1
  · rfl
  rw [div_pow, sq_sqrt hy.le, one_sub_div hy.ne', sqrt_div hxy.le]
  field_simp

variable {A : ArrayOn ι} {i j : ι}

lemma edge_pair (hne : i ≠ j) (hs : A i j = A j i) (t : ℝ) :
    edgeSum {i,j} (diag A) A (segment (diag A) A t) = 2*A i j/√(A i i*A j j - (t*A i j)^2) := by
  have he : rest {i,j} i j = ∅ := by simp [rest, hne]
  have he' : rest {i,j} j i = ∅ := by ext; simp [rest]; grind
  simp only [edgeSum, sum_insert (show i ∉ ({j} : Finset ι) by simp [hne]), sum_singleton,
    factor, he, he', empty_ratio, ite_eq_right hne, ite_eq_right hne.symm]
  have hdiag (k : ι) : segment (diag A) A t k k = A k k := by simp [segment, diag]; ring
  simp only [pairDet, hdiag, diag, ite_true, sub_self, zero_mul, add_zero, zero_add]
  simp only [segment, diag, ite_eq_right hne, ite_eq_right hne.symm, sub_zero, mul_zero,
    zero_add, ← hs, mul_comm (A j j) (A i i)]
  ring

/-- Exact bivariate reduction with unequal variances. Only the same
positive-definite Plackett premise as for the higher-dimensional bounds is used. -/
theorem bivariate (hP : Plackett ι) (hne : i ≠ j) (hp : Positive {i,j} A)
    (hi : 0 < A i i) (hj : 0 < A j j) (hdet : A i j ^ 2 < A i i * A j j) :
    ratio {i,j} A = 1 + 2 / π * arcsin (A i j / √(A i i * A j j)) := by
  let I : Finset ι := {i,j}
  have hd : ∀ k ∈ I, 0 < A k k := by
    intro k hk
    rcases mem_insert.mp hk with h | h
    · exact h.symm ▸ hi
    · exact (mem_singleton.mp h).symm ▸ hj
  have hs := hp.1 i (by simp) j (by simp)
  let f (t : ℝ) := π * ratio I (segment (diag A) A t) - 2 * arcsin (t*A i j/√(A i i*A j j))
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have h₁ := hP I (diag A) A (positive_diagonal hd) hp (by simp [diag]) t ht
    have he := (h₁.const_mul π).sub (derivative_arcsine hdet ht)
    rw [mul_div_cancel₀ _ pi_pos.ne', show I = {i,j} from rfl, edge_pair hne hs, sub_self] at he
    exact he
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
  have h₀ : segment (diag A) A 0 = diag A := by funext i j; simp [segment]
  have h₁ : segment (diag A) A 1 = A := by funext i j; simp [segment]
  simp only [f, h₀, h₁, ratio_diag I A hd, mul_one, zero_mul, zero_div, arcsin_zero, mul_zero,
    one_mul, sub_zero, div_one] at he
  change ratio I A = _
  apply mul_left_cancel₀ pi_pos.ne'
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ pi_pos.ne']
  linarith only [he]

end PachSelection.Orthant
