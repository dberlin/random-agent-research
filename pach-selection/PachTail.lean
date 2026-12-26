module

public import PachRowsPrice

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp

variable {d : ℕ}

/-- Original indices after removing the n smallest weights, with ties resolved
by the sorting permutation used in the spectral product. -/
noncomputable def weightTail (z : Fin d → ℝ) (n : ℕ) : Finset (Fin d) :=
  (univ.filter fun i : Fin d => n ≤ i.val).map (Tuple.sort z).toEmbedding

theorem weightTail_card (z : Fin d → ℝ) (n : ℕ) : (weightTail z n).card = d - n := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin d => i.val < n)
  simp only [not_lt, Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  rw [weightTail, card_map]
  omega

private theorem tail_factorization {z w : Fin d → ℝ} (hz : ∀ i, 0 < z i)
    {J : Finset (Fin d)} {n : ℕ} (hn : n ≤ d) (hJ : J ⊆ weightTail z n) (τ γ c : ℝ) :
    let f (i : Fin d) (x : ℝ) := if i.val < n then γ * x else 1 + γ ^ 2 * x
    ((∏ i ∈ J, w i) * τ^(d - J.card - n) * ∏ i, f i (c * z (Tuple.sort z i))) /
      (∏ i, z i) = (γ * c)^n * (∏ i ∈ J, w i * (1 + γ^2 * c * z i) / z i) *
        ∏ i ∈ weightTail z n \ J, τ * (1 + γ^2 * c * z i) / z i := by
  intro f
  let p := Tuple.sort z
  let g := fun i => (1 + γ^2 * c * z i) / z i
  let F := fun i => f i (c * z (p i)) / z (p i)
  have hsplit : (∏ i, F i) = (γ * c)^n * ∏ i ∈ weightTail z n, g i := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin d => i.val < n) F]
    simp only [not_lt]
    congr 1
    · trans ∏ _i ∈ univ.filter (fun i : Fin d => i.val < n), γ * c
      · refine prod_congr rfl fun i hi => ?_
        simp only [F, f, ite_eq_left (mem_filter.mp hi).2, ← mul_assoc]
        exact mul_div_cancel_right₀ _ (hz _).ne'
      · rw [prod_const, Fin.card_filter_val_lt, min_eq_right hn]
    · rw [weightTail, prod_map]
      refine prod_congr rfl fun i hi => ?_
      simp only [F, f, ite_eq_right (not_lt.mpr (mem_filter.mp hi).2), g, p,
        Equiv.coe_toEmbedding, mul_assoc]
  have hdiv : (∏ i, f i (c * z (p i))) / (∏ i, z i) = ∏ i, F i := by
    unfold F
    rw [prod_div_distrib, Equiv.prod_comp p z]
  have hcard : (weightTail z n \ J).card = d - J.card - n := by
    rw [card_sdiff_of_subset hJ, weightTail_card]; omega
  have hprod (s : Finset (Fin d)) (b : Fin d → ℝ) :
      (∏ i ∈ s, b i * (1 + γ^2 * c * z i) / z i) = (∏ i ∈ s, b i) * ∏ i ∈ s, g i := by
    simp only [g, mul_div_assoc, prod_mul_distrib]
  rw [mul_div_assoc, hdiv, hsplit, ← prod_sdiff hJ, hprod J w,
    hprod _ (fun _ => τ), prod_const, hcard]
  ring

/-- Normalized determinant comparison on the actual row and PSD pencil. No
rank assumption on the retained rows and no simultaneous eigenbasis. -/
theorem clipped_pencil_product {B H : Fin d → Matrix (Fin d) (Fin d) ℝ}
    {z w : Fin d → ℝ} {I J : Finset (Fin d)} {v : Fin d → Fin d → ℝ}
    (hB : ∀ i, (B i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε : ε < 1)
    (hz : ∀ i, 0 < z i) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hJI : J ⊆ I) (hv : ∀ i, ‖toLp 2 (v i)‖ ≤ 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ z i) (hwSum : ∑ i, w i ≤ 2 * d)
    (n : ℕ) (hn : n ≤ d) (hJ : J ⊆ weightTail z n)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (he : A = ∑ i, z i • (vecMulVec (v i) (v i) + γ • (H i + B i)))
    (hcut : ∀ i : Fin d, n ≤ i.val → τ ≤ hA.eigenvalues (Tuple.sort hA.eigenvalues i)) :
    let c := 1 - ε
    Real.exp (-3 * γ * d) * (rowGram v I).det * (γ * c)^n *
      (∏ i ∈ J, w i * (1 + γ^2 * c * z i) / z i) *
      (∏ i ∈ weightTail z n \ J, τ * (1 + γ^2 * c * z i) / z i) ≤ A.det / ∏ i, z i := by
  let V := fun i => vecMulVec (v i) (v i)
  have hV (i) : (V i).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i)
  let Y := ∑ i, w i • V i
  have hY : Y.PosSemidef := posSemidef_sum _ fun i _ => (hV i).smul (hw i).1
  have hYA : (A - Y).PosSemidef := by
    rw [he, show Y = ∑ i, w i • V i from rfl, ← sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [smul_add, add_sub_right_comm, ← sub_smul]
    exact ((hV i).smul (sub_nonneg.mpr (hw i).2)).add
      ((((hH i).add (hB i)).smul hγ.le).smul (hz i).le)
  have hpos : A.PosSemidef := by simpa only [sub_add_cancel] using hYA.add hY
  have hAB : (A - γ • ∑ i, z i • B i).PosSemidef := by
    rw [he, Finset.smul_sum, ← sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [smul_comm γ (z i), ← smul_sub, smul_add γ, ← add_assoc, add_sub_cancel_right]
    exact ((hV i).add ((hH i).smul hγ.le)).smul (hz i).le
  have hkeep : (Y - ∑ i ∈ J, w i • V i).PosSemidef := by
    unfold Y
    rw [← sum_sdiff (subset_univ J), add_sub_cancel_right]
    exact posSemidef_sum _ fun i _ => (hV i).smul (hw i).1
  have hcost : Y.trace ≤ 2 * d := by
    rw [show Y = ∑ i, w i • V i from rfl, trace_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) hwSum
    have hh := real_inner_self_eq_norm_sq (toLp 2 (v i))
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at hh
    rw [trace_smul, smul_eq_mul, show V i = vecMulVec (v i) (v i) from rfl, trace_vecMulVec, hh]
    exact mul_le_of_le_one_right (hw i).1 (pow_le_one₀ (norm_nonneg _) (hv i))
  have hlen := card_le_card hJ
  rw [weightTail_card] at hlen
  have hp := retained_clipped_bound hpos hY hYA hB hsum htr hmass hε hz hγ hτ hτ₁ hAB
    hJI (fun i _ => hv i) (fun i _ => (hw i).1) hkeep hcost n (by omega) hcut
  intro c
  refine le_trans ?_ (div_le_div_of_nonneg_right hp (prod_nonneg fun i _ => (hz i).le))
  have ht := tail_factorization (w := w) hz hn hJ τ γ c
  dsimp only at ht ⊢
  rw [mul_assoc (Real.exp _ * _ * _), mul_assoc (Real.exp _ * _), ← mul_assoc ((γ * c)^n), ← ht]
  exact le_of_eq (by unfold c; ring)

end PachSelection
