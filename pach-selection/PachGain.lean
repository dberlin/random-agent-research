module
public import PachThreshold
public import PachClip

@[expose] public section
namespace PachSelection
open Finset

variable {d n : ℕ} {z w : Fin d → ℝ} {γ c τ : ℝ}

/-- Reserve exactly one cheap tail factor for each weak eigenvalue. -/
theorem exists_cheap_reserve (z : Fin d → ℝ) (b : ℝ) (hn : 8 * n ≤ d)
    (hsmall : d ≤ 2 * (univ.filter fun i => z i < b).card) :
    ∃ S ⊆ weightTail z n, S.card = n ∧ ∀ i ∈ S, z i < b := by
  let T := weightTail z n
  let L := univ.filter fun i => z i < b
  have ht : T.card = d - n := weightTail_card z n
  have h := card_union_add_card_inter T L
  have hu : (T ∪ L).card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
  change d ≤ 2 * L.card at hsmall
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq (show n ≤ (T ∩ L).card by omega)
  exact ⟨S, fun _ hi => (mem_inter.mp (hs hi)).1, he, fun _ hi =>
    (mem_filter.mp (mem_inter.mp (hs hi)).2).2⟩

private theorem clipped_retained_price (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (E J : Finset (Fin d))
    (hw : ∀ i, w i = min (z i) (if i ∈ E then 1 else 1 / γ)) :
    (γ ^ 2 * c) ^ (univ.filter fun i => w i < z i).card ≤
      ∏ i ∈ J, w i * (1 + γ ^ 2 * c * z i) / z i := by
  let F := fun i => w i * (1 + γ ^ 2 * c * z i) / z i
  have h₁ : γ ^ 2 * c ≤ 1 :=
    (mul_le_of_le_one_left hc.le (pow_le_one₀ hγ.le hγ₁)).trans hc₁
  have hsub : (J.filter fun i => w i < z i) ⊆ (univ.filter fun i => w i < z i) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  rw [← prod_filter_mul_prod_filter_not J (fun i => w i < z i) F]
  refine le_trans (b := (γ ^ 2 * c) ^ (J.filter fun i => w i < z i).card * 1)
    (by rw [mul_one]; exact pow_le_pow_of_le_one (by positivity) h₁ (card_le_card hsub)) ?_
  refine mul_le_mul ?_ ?_ zero_le_one (prod_nonneg fun i _ => ?_)
  · rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    have hlt := (mem_filter.mp hi).2
    by_cases h : i ∈ E
    · exact clip_retained_narrow (hz i) (by simpa [h] using hw i) hlt
    · exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : γ ^ 2 ≤ γ) hc.le)
        (clip_retained_wide (hz i) hγ (by simpa [h] using hw i) hlt)
  · have hone : (∏ _i ∈ J.filter (fun i => ¬w i < z i), (1 : ℝ)) = 1 := by simp
    apply hone.ge.trans
    refine prod_le_prod₀ (fun _ _ => zero_le_one) fun i hi => ?_
    have he : w i = z i := le_antisymm ((hw i).le.trans (min_le_left _ _))
      (not_lt.mp (mem_filter.mp hi).2)
    exact clip_retained_unclipped (hz i) hc he
  · have hzi := hz i
    have hp : 0 < w i := by rw [hw]; split <;> positivity
    dsimp [F]
    positivity

/-- An arbitrary reserve S can cancel the same number of prefix factors.
Outside S only genuinely omitted rows pay the spectral cutoff price. -/
theorem clipped_tail_gain (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (E I S : Finset (Fin d))
    (hw : ∀ i, w i = min (z i) (if i ∈ E then 1 else 1 / γ))
    (hs : S ⊆ weightTail z n) (hsn : S.card ≤ n) (hcheap : ∀ i ∈ S, z i ≤ γ * c * τ) :
    ∃ J ⊆ I, J ⊆ weightTail z n ∧
      (γ * c) ^ (n - S.card) * (γ ^ 2 * c) ^ (univ.filter fun i => w i < z i).card *
        (τ * γ ^ 2 * c) ^ (d - I.card) ≤
      (γ * c) ^ n * (∏ i ∈ J, w i * (1 + γ ^ 2 * c * z i) / z i) *
        ∏ i ∈ weightTail z n \ J, τ * (1 + γ ^ 2 * c * z i) / z i := by
  let T := weightTail z n
  let J := (T \ S) ∩ I
  have hj : J ⊆ I := inter_subset_right
  have hjt : J ⊆ T := inter_subset_left.trans sdiff_subset
  refine ⟨J, hj, hjt, ?_⟩
  let U := T \ J
  let f := fun i => τ * (1 + γ ^ 2 * c * z i) / z i
  let g := fun i => w i * (1 + γ ^ 2 * c * z i) / z i
  have hsu : S ⊆ U := fun i hi => mem_sdiff.mpr ⟨hs hi,
    fun hij => (mem_sdiff.mp (mem_inter.mp hij).1).2 hi⟩
  have hsub : U \ S ⊆ Iᶜ := by
    intro i hi
    obtain ⟨hU, hnS⟩ := mem_sdiff.mp hi
    obtain ⟨hT, hnJ⟩ := mem_sdiff.mp hU
    exact mem_compl.mpr fun hiI => hnJ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hT, hnS⟩, hiI⟩)
  have hcost : (τ * γ ^ 2 * c) ^ (d - I.card) ≤ ∏ i ∈ U \ S, f i := by
    have hcard := card_le_card hsub
    rw [card_compl, Fintype.card_fin] at hcard
    have h₁ : τ * γ ^ 2 * c ≤ 1 :=
      (mul_le_of_le_one_left hc.le ((mul_le_of_le_one_left (sq_nonneg _) hτ₁).trans
        (pow_le_one₀ hγ.le hγ₁))).trans hc₁
    refine (pow_le_pow_of_le_one (by positivity) h₁ hcard).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => clip_omitted (hz i) hτ
  have hcancel : 1 ≤ (γ * c) ^ S.card * ∏ i ∈ S, f i := by
    rw [← prod_const, ← prod_mul_distrib]
    have hone : (∏ _i ∈ S, (1 : ℝ)) = 1 := by simp
    apply hone.ge.trans
    refine prod_le_prod₀ (fun _ _ => zero_le_one) fun i hi => ?_
    dsimp [f]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (hz i)).2
    rw [one_mul, ← mul_assoc]
    have hzi := hz i
    exact (hcheap i hi).trans (le_mul_of_one_le_right (by positivity) (by linarith [show 0 ≤ γ ^ 2 * c * z i by positivity]))
  have hkeep := clipped_retained_price hz hγ hγ₁ hc hc₁ E J hw
  have hg : 0 ≤ ∏ i ∈ J, g i := le_trans (by positivity) hkeep
  calc
    _ ≤ (γ * c) ^ (n - S.card) * (∏ i ∈ J, g i) * (∏ i ∈ U \ S, f i) * 1 := by
      rw [mul_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hkeep (by positivity)) hcost
        (by positivity) (mul_nonneg (by positivity) hg)
    _ ≤ (γ * c) ^ (n - S.card) * (∏ i ∈ J, g i) * (∏ i ∈ U \ S, f i) *
        ((γ * c) ^ S.card * ∏ i ∈ S, f i) :=
      mul_le_mul_of_nonneg_left hcancel (mul_nonneg (mul_nonneg (by positivity) hg)
        (le_trans (by positivity) hcost))
    _ = (γ * c) ^ n * (∏ i ∈ J, g i) * ∏ i ∈ U, f i := by
      rw [← prod_sdiff hsu, show (γ * c) ^ n = (γ * c) ^ (n - S.card) * (γ * c) ^ S.card by
        rw [← pow_add, Nat.sub_add_cancel hsn]]
      ring

open Matrix

/-- Combine the two cutoff regimes with the actual row pencil. In the cheap
regime the reserve removes the entire prefix price. In either regime the
omitted rows cost at most one factor per missing Gram row. -/
theorem clipped_pencil_gain {B H : Fin d → Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (E I : Finset (Fin d)) (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ ≤ 1)
    (hw : ∀ i, w i = min (z i) (if i ∈ E then 1 else 1 / γ))
    (hwSum : ∑ i, w i ≤ 2 * (d : ℝ)) (hA : A.IsHermitian)
    (he : A = ∑ i, z i • (vecMulVec (v i) (v i) + γ • (H i + B i)))
    (ℓ : ℕ) (hcase : weakCount hA τ ≤ ℓ ∨ (8 * weakCount hA τ ≤ d ∧
      d ≤ 2 * (univ.filter fun i => z i < γ * (1 - ε) * τ).card)) :
    let c := 1 - ε
    Real.exp (-3 * γ * d) * (rowGram v I).det * (γ * c) ^ ℓ *
      (γ ^ 2 * c) ^ (univ.filter fun i => w i < z i).card *
      (τ * γ ^ 2 * c) ^ (d - I.card) ≤ A.det / ∏ i, z i := by
  let n := weakCount hA τ
  let c := 1 - ε
  have hc : 0 < c := sub_pos.mpr hε
  have hc₁ : c ≤ 1 := sub_le_self _ hε₀
  have hn : n ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨S, hs, hsn, hr, hcheap⟩ : ∃ S ⊆ weightTail z n, S.card ≤ n ∧
      n - S.card ≤ ℓ ∧ ∀ i ∈ S, z i ≤ γ * c * τ := by
    rcases hcase with hl | ⟨h8, hsmall⟩
    · exact ⟨∅, empty_subset _, by simp, by simpa [n] using hl, by simp⟩
    · obtain ⟨S, hs, hcard, hS⟩ := exists_cheap_reserve z _ h8 hsmall
      exact ⟨S, hs, hcard.le, by simp [n, hcard], fun i hi => (hS i hi).le⟩
  obtain ⟨J, hJI, hJT, hp⟩ := clipped_tail_gain hz hγ hγ₁ hc hc₁ hτ hτ₁ E I S hw hs hsn hcheap
  have hw' : ∀ i, 0 ≤ w i ∧ w i ≤ z i := by
    intro i
    have hzi := hz i
    rw [hw]
    exact ⟨by split <;> positivity, min_le_left _ _⟩
  have hdet := clipped_pencil_product hB hH hsum htr hmass hε hz hγ hτ hτ₁ hJI hv hw'
    hwSum n hn hJT hA he (weakCount_cut hA τ)
  have hprice : (γ * c) ^ ℓ ≤ (γ * c) ^ (n - S.card) :=
    pow_le_pow_of_le_one (by positivity) ((mul_le_of_le_one_left hc.le hγ₁).trans hc₁) hr
  have hG := (rowGram_posSemidef v I).det_nonneg
  apply le_trans _ hdet
  rw [mul_assoc (Real.exp _ * _), mul_assoc (Real.exp _ * _),
    mul_assoc (Real.exp _ * _), mul_assoc (Real.exp _ * _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le hG)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice
    (by positivity)) (by positivity)) hp

end PachSelection
