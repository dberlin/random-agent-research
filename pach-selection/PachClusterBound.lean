module

public import PachClusterReflection

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open MeasureTheory Finset
variable {m : ℕ}

lemma union_bound {a b y : ℝ} (hy : 0 < y → 0 < a+b) :
    test y * test y + test a * test b ≤ test b + test a := by
  unfold test
  by_cases h : 0 < y
  · have h' := hy h
    rw [ite_eq_left h]
    split_ifs <;> first | norm_num1; done | linarith
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

lemma mask_union (d : ℝ) {t : ℝ} (ht : t < 1) (x : Fin (m+2) → ℝ) :
    mask univ (rows m d 0) x + mask univ (rows m d t) x ≤
      mask (univ.erase 0) (rows m d t) x + mask (univ.erase (Fin.succ 0)) (rows m d t) x := by
  rw [full,full,erase_first,erase_second]
  simp only [neg_zero,zero_mul,zero_add,sub_zero,one_mul,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right
  · apply union_bound
    intro hx
    linarith only [mul_pos (sub_pos.mpr ht) hx]
  · exact prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

/-- Unless the extremes are exactly opposed, their union contains the
central halfspace. This gives a uniform estimate; no selection of an
angular inverse or subsequential convergence of the angle is needed. -/
lemma extreme_bound (m : ℕ) (d : ℝ) {t : ℝ} (ht : t < 1) :
    (chance univ (rows m d 0) + chance univ (rows m d t))/2 ≤ deletion (rows m d t) 0 := by
  have hi := mask_integrable univ (rows m d 0)
  have hj := mask_integrable univ (rows m d t)
  have hk := mask_integrable (univ.erase 0) (rows m d t)
  have hl := mask_integrable (univ.erase (Fin.succ 0)) (rows m d t)
  have h := integral_mono (hi.add hj) (hk.add hl) (mask_union d ht)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_add hk hl] at h
  change chance univ (rows m d 0) + chance univ (rows m d t) ≤
    deletion (rows m d t) 0 + deletion (rows m d t) (Fin.succ 0) at h
  rw [← reflected] at h
  linarith only [h]

lemma product_bound (m : ℕ) (d : ℝ) {t : ℝ} (ht : t < 1) :
    chance univ (rows m d t)^m * ((chance univ (rows m d 0)+chance univ (rows m d t))/2)^2 ≤
      ∏ i, deletion (rows m d t) i := by
  let u := rows m d t
  have hp := chance_nonneg univ u
  have hq := chance_nonneg univ (rows m d 0)
  have he := extreme_bound m d ht
  have hm : chance univ u ^ m ≤ ∏ i : Fin m, deletion u i.succ.succ := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun _ _ => hp) (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
        deletion_least u i.succ.succ)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,← reflected,← mul_assoc,← sq,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (add_nonneg hq hp) (by norm_num)) he 2) hm
    (pow_nonneg hp m) (sq_nonneg _)

end PachSelection.Spherical.Cluster
