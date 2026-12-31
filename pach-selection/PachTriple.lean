module

public import PachRegularDeficit

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma small_ratio {J : Finset ι} (ha : Positive J A) (hc : J.card ≤ 1) : ratio J A = 1 := by
  have hd : ∀ i ∈ J, 0 < A i i := fun _ hi => positive_diag_entry ha hi
  rw [← ratio_diag J A hd]
  refine ratio_congr fun i hi j hj => ?_
  have e := card_le_one.mp hc i hi j hj
  rw [diag, ite_eq_left e, e]

lemma triple_factor (hp : Positive I A) (hc : I.card = 3) {i j : ι} (hi : i ∈ I)
    (hj : j ∈ I) (hne : i ≠ j) : factor I A i j = 1 / √(pairDet A i j) := by
  have he : (rest I i j).card ≤ 1 := by
    rw [rest, card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩), card_erase_of_mem hi, hc]
  rw [factor, ite_eq_right hne, small_ratio (conditional_positive hp hi hj hne) he]

/-- Three-coordinate sign formula, obtained by cancellation of the
singleton conditional probabilities in Plackett's formula. -/
theorem triple (hP : Plackett ι) (hp : Positive I A) (hc : I.card = 3)
    (hd : ∀ i ∈ I, A i i = 1) :
    π*(ratio I A - 1) = ∑ i ∈ I, ∑ j ∈ I, arcsin (A i j - diag A i j) := by
  have hdiag : ∀ i ∈ I, 0 < A i i := fun i hi => positive_diag_entry hp hi
  have hp' := positive_diagonal hdiag
  let C := segment (diag A) A
  let d (i j : ι) := A i j - diag A i j
  let u (i j : ι) (t : ℝ) := arcsin (t * d i j)
  let f (t : ℝ) := π * ratio I (C t) - ∑ i ∈ I, ∑ j ∈ I, u i j t
  have hU (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      HasDerivAt (u i j) (d i j * factor I (C t) i j) t := by
    by_cases hij : i = j
    · subst j
      simpa [u,d,diag] using hasDerivAt_const t (arcsin (0:ℝ))
    have hdet := positive_pair_det hp hi hj hij
    rw [pairDet, hd i hi, hd j hj, one_mul, sub_pos] at hdet
    have hdd : d i j = A i j := by simp [d, diag, hij]
    have ht' : (t*d i j)^2 < 1 := by
      rw [mul_pow, hdd]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [ht.1,ht.2] : t^2 ≤ 1)).trans_lt hdet
    have he : pairDet (C t) i j = 1 - (t*d i j)^2 := by
      simp [C, segment, pairDet, hd i hi, hd j hj, diag, hij, hdd]
    have h₁ := (hasDerivAt_arcsin (x := t*d i j) (by intro h; rw [h] at ht'; norm_num at ht')
      (by intro h; rw [h] at ht'; norm_num at ht')).comp t ((hasDerivAt_id' t).mul_const (d i j))
    rw [triple_factor (positive_segment hp' hp ht) hc hi hj hij, he, mul_comm]
    rw [one_mul] at h₁
    exact h₁
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => π * ratio I (C z)) (edgeSum I (diag A) A (C t)) t := by
    have h := (hP I _ _ hp' hp (by simp [diag]) t ht).const_mul π
    rwa [mul_div_cancel₀ _ pi_pos.ne'] at h
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_
    unfold u
    fun_prop
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hcont (by
    intro t ht
    have h := (hf t (Set.Ioo_subset_Icc_self ht)).sub (HasDerivAt.fun_sum fun i hi =>
      HasDerivAt.fun_sum fun j hj => hU t ht i hi j hj)
    rw [show (∑ i ∈ I, ∑ j ∈ I, d i j * factor I (C t) i j) = edgeSum I (diag A) A (C t) from rfl,
      sub_self] at h
    exact h)
  have h₀ : C 0 = diag A := by funext i j; simp [C, segment]
  have h₁ : C 1 = A := by funext i j; simp [C, segment]
  simp only [f,h₀,h₁,u,d,ratio_diag I A hdiag,mul_one,one_mul,zero_mul,arcsin_zero,sum_const_zero,
    sub_zero,div_one] at he
  linarith only [he]

end PachSelection.Orthant
