module

public import PachComparison
public import PachDeletion
public import PachPrice
public import PachTopGram

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp

variable {d : ℕ}

/-- Keep exactly the priced rows. The comparison matrix may have additional
positive terms in directions unrelated to the selected rows. -/
theorem retained_gram_le_top_product {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.PosSemidef)
    {I J : Finset (Fin d)} {v : Fin d → Fin d → ℝ} {w : Fin d → ℝ}
    (hJI : J ⊆ I) (hv : ∀ i ∈ I \ J, ‖toLp 2 (v i)‖ ≤ 1) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hkeep : (Y - ∑ i ∈ J, w i • vecMulVec (v i) (v i)).PosSemidef) :
    let a := hY.isHermitian.eigenvalues
    (rowGram v I).det * ∏ i ∈ J, w i ≤
      ∏ i : Fin d with d - J.card ≤ i.val, a (Tuple.sort a i) := by
  let V : Matrix J (Fin d) ℝ := Matrix.of fun i : J => √(w i) • v i
  have hV : Vᵀ * V = ∑ i ∈ J, w i • vecMulVec (v i) (v i) := by
    ext j k
    rw [Matrix.mul_apply, Matrix.sum_apply, ← Finset.sum_coe_sort J]
    refine sum_congr rfl fun i _ => ?_
    simp only [V, transpose_apply, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      vecMulVec_apply]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i i.property)]
  have hcomp : (Y - (1 : ℝ) • (Vᵀ * V)).PosSemidef := by rwa [one_smul, hV]
  have hdim : Fintype.card J ≤ d := by simpa using card_le_univ J
  refine (le_weightedRowGram_det hJI hv hw).trans ?_
  change (V * Vᵀ).det ≤ _
  have ht := det_gram_eq_top_product V hdim
  simp only [Fintype.card_coe] at ht
  rw [ht]
  refine prod_le_prod₀ (fun i _ => (gram_psd V).eigenvalues_nonneg _) (fun i _ => ?_)
  simpa only [one_mul] using sorted_eigenvalues_dominate hY.isHermitian
    (gram_psd V).isHermitian zero_le_one hcomp i

/-- Combine the two independently ordered spectral comparisons with row
selection. The cutoff condition only concerns the spectrum of A itself. -/
theorem retained_clipped_bound {A Y : Matrix (Fin d) (Fin d) ℝ}
    {B : Fin d → Matrix (Fin d) (Fin d) ℝ} {z w : Fin d → ℝ}
    {I J : Finset (Fin d)} {v : Fin d → Fin d → ℝ}
    (hA : A.PosSemidef) (hY : Y.PosSemidef) (hAY : (A - Y).PosSemidef)
    (hB : ∀ i, (B i).PosSemidef) (hsum : (1 - ∑ i, B i).PosSemidef)
    (htr : ∀ i, (B i).trace ≤ 1) {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace)
    (hε : ε < 1) (hz : ∀ i, 0 < z i) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hAB : (A - γ • ∑ i, z i • B i).PosSemidef)
    (hJI : J ⊆ I) (hv : ∀ i ∈ I \ J, ‖toLp 2 (v i)‖ ≤ 1) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hkeep : (Y - ∑ i ∈ J, w i • vecMulVec (v i) (v i)).PosSemidef)
    (hcost : Y.trace ≤ 2 * d) (n : ℕ) (hn : n ≤ d - J.card)
    (hcut : let α := hA.isHermitian.eigenvalues
            ∀ i : Fin d, n ≤ i.val → τ ≤ α (Tuple.sort α i)) :
    let f (i : Fin d) (x : ℝ) := if i.val < n then γ * x else 1 + γ ^ 2 * x
    Real.exp (-3 * γ * d) * ((rowGram v I).det * (∏ i ∈ J, w i) * τ^(d - J.card - n)) *
      (∏ i, f i ((1 - ε) * z (Tuple.sort z i))) ≤ A.det := by
  let r := d - J.card
  let y := hY.isHermitian.eigenvalues
  let μ := fun i => y (Tuple.sort y i)
  let a := fun i : Fin d => if i.val < r then τ else μ i
  have hμ (i) : 0 ≤ μ i := hY.eigenvalues_nonneg _
  have ha (i : Fin d) : 0 ≤ a i := by unfold a; split <;> first | exact hτ | exact hμ _
  have hsumμ : ∑ i, μ i = Y.trace := by
    rw [Equiv.sum_comp (Tuple.sort y) y, hY.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have htotal : (∑ i : Fin d with n ≤ i.val, a i) ≤ 3 * d := by
    calc
      _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ha i
      _ ≤ ∑ i, (1 + μ i) := by
        refine sum_le_sum fun i _ => ?_
        unfold a
        split
        · exact hτ₁.trans (le_add_of_nonneg_right (hμ i))
        · exact le_add_of_nonneg_left zero_le_one
      _ ≤ _ := by rw [sum_add_distrib, hsumμ]; simp; linarith
  have hprice := clipped_spectral_det_lower_bound (a := a) hA hB hsum htr hmass hε hz n hγ
    (fun i _ => ha i) htotal (by
      intro α i hi
      unfold a
      split
      · exact hcut i hi
      · simpa only [one_mul] using sorted_eigenvalues_dominate hA.isHermitian hY.isHermitian
          zero_le_one (by rwa [one_smul]) i)
    (sorted_eigenvalues_dominate hA.isHermitian (weighted_isHermitian hB z) hγ.le hAB)
  have hprod : (∏ i : Fin d with n ≤ i.val, a i) =
      (∏ i : Fin d with r ≤ i.val, μ i) * τ^(r-n) := by
    let S := univ.filter (fun i : Fin d => n ≤ i.val)
    let L := univ.filter (fun i : Fin d => i.val < r)
    let K := univ.filter (fun i : Fin d => i.val < n)
    have hs : S.filter (fun i => ¬ i.val < r) = univ.filter (fun i : Fin d => r ≤ i.val) := by
      ext i; simp [S]; omega
    have hl : S.filter (fun i => i.val < r) = L \ K := by
      ext i; simp [S,L,K]; omega
    have hkl : K ⊆ L := fun i hi => mem_filter.mpr ⟨mem_univ _,
      lt_of_lt_of_le (mem_filter.mp hi).2 hn⟩
    have hcard : (L \ K).card = r-n := by
      rw [card_sdiff_of_subset hkl]
      simp only [L, K, Fin.card_filter_val_lt, min_eq_right (show r ≤ d from Nat.sub_le _ _),
        min_eq_right (show n ≤ d from hn.trans (Nat.sub_le _ _))]
    change (∏ i ∈ S, a i) = _
    rw [← prod_filter_not_mul_prod_filter S (fun i => i.val < r) a, hs, hl]
    congr 1
    · exact prod_congr rfl fun i hi => ite_eq_right (not_lt.mpr (mem_filter.mp hi).2)
    · trans ∏ _i ∈ L \ K, τ
      · exact prod_congr rfl fun i hi => ite_eq_left (mem_filter.mp (mem_sdiff.mp hi).1).2
      · rw [prod_const, hcard]
  rw [hprod] at hprice
  intro f
  refine le_trans ?_ hprice
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (retained_gram_le_top_product hY hJI hv hw hkeep)
      (pow_nonneg hτ _)) (Real.exp_pos _).le) ?_
  refine prod_nonneg fun i _ => ?_
  have hpos := mul_pos (sub_pos.mpr hε) (hz (Tuple.sort z i))
  unfold f
  split
  · exact (mul_pos hγ hpos).le
  · exact add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hpos.le)

end PachSelection
