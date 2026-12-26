module
public import PachGain
public import PachDeterminant

@[expose] public section
namespace PachSelection
open Matrix Finset Real

variable {d : ℕ} {x s ε : ℝ}

/-- Scalar room for both spectral thresholds, the cheap reserve and the
omitted-row price. The same small deficit controls them all. -/
theorem pencil_cutoff_room (hd : 0 < d) (hx : 80 ≤ x) (hs : 0 ≤ s) (hsx : s ≤ x / 100)
    (hε : ε ≤ exp (-s / 2) / 2) :
    let γ := exp (-s)
    let a := exp (-x / 8) / d
    let b := exp (-x / 4)
    exp (-x / 5) < γ * a * d / 2 ∧
    exp (-x / 2) < γ * a * b * d * (3 / 8 : ℝ) ∧
    b ≤ γ * (1 - ε) * exp (-x / 5) ∧
    exp (-x) ≤ exp (-x / 2) * γ ^ 2 * (1 - ε) ∧
    exp (-exp (-s / 2)) ≤ 1 - ε := by
  intro γ a b
  let q := exp (-s / 2)
  have hq : 0 < q := exp_pos _
  have hq₁ : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : exp (-q) ≤ 1 - ε := by
    change ε ≤ q / 2 at hε
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp q) (show 0 ≤ 1 - ε by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hε hq.le]
  have hgap (u v : ℝ) (h : u + 2 ≤ v) : 3 * exp u ≤ exp v := by
    have hh : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
    exact (mul_le_mul_of_nonneg_right hh (exp_pos u).le).trans (by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith))
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have ha : γ * a * d = exp (-s - x / 8) := by
    unfold a γ
    rw [mul_assoc, div_mul_cancel₀ _ hd', ← exp_add]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  · rw [ha]
    linarith only [hgap (-x / 5) (-s - x / 8) (by linarith), exp_pos (-x / 5)]
  · rw [mul_right_comm (γ * a) b, ha]
    unfold b
    rw [← exp_add]
    linarith only [hgap (-x / 2) (-s - x / 8 + -x / 4) (by linarith), exp_pos (-x / 2)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (exp_pos _).le) (exp_pos _).le)
    unfold b γ
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by unfold γ; positivity))
    unfold γ
    rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith

/-- The almost-complete Gram bonus absorbs all missing rows exactly. The
forced-row gain pays for large exceptional sets; a small set costs O(d√γ). -/
theorem absorb_pencil_price {F g G τ : ℝ} {m ℓ t : ℕ} {p : ℝ}
    (hs : 0 ≤ s) (hsx : s ≤ x) (hg : 0 ≤ g)
    (hpaid : (d : ℝ) * exp (-s) ≤ p → 3 * s * p ≤ 2 * g)
    (hl : (ℓ : ℝ) ≤ p) (hld : ℓ ≤ d) (hm : (m : ℝ) ≤ p + exp (-s) * d) (hmd : m ≤ d)
    (hc : exp (-exp (-s / 2)) ≤ 1 - ε)
    (hcost : exp (-x) ≤ τ * exp (-s) ^ 2 * (1 - ε))
    (hG : exp (2 * F + 2 * g + t * x) ≤ G * (1 + exp (-x / 2)) ^ (2 * d)) :
    exp (2 * F - 17 * d * exp (-s / 2)) ≤
      exp (-3 * exp (-s) * d) * G * (exp (-s) * (1 - ε)) ^ ℓ *
        (exp (-s) ^ 2 * (1 - ε)) ^ m * (τ * exp (-s) ^ 2 * (1 - ε)) ^ t := by
  let γ := exp (-s)
  let q := exp (-s / 2)
  have hq : 0 < q := exp_pos _
  have hγ : 0 < γ := exp_pos _
  have hγq : γ ≤ q := exp_le_exp.mpr (by linarith)
  have hsq : s * γ ≤ 2 * q := by
    have he : exp (s / 2) * γ = q := by
      unfold q γ
      rw [← exp_add]; congr 1; ring
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s / 2)) hγ.le
    rw [he] at h
    linarith
  have hd : (0 : ℝ) ≤ d := by positivity
  have hsq' := mul_le_mul_of_nonneg_right hsq hd
  have hpg : 3 * s * p ≤ 2 * g + 6 * d * q := by
    by_cases h : (d : ℝ) * γ ≤ p
    · exact (hpaid h).trans (le_add_of_nonneg_right (by positivity))
    · linarith only [hg, hsq', mul_le_mul_of_nonneg_left (le_of_not_ge h) hs]
  have hc' : 0 < 1 - ε := (exp_pos _).trans_le hc
  have hg' : 0 < G := pos_of_mul_pos_left ((exp_pos _).trans_le hG) (by positivity)
  have hbase : exp (2 * F + 2 * g + t * x - (2 * d : ℕ) * q) ≤ G := by
    rw [exp_sub, div_le_iff₀ (exp_pos _), exp_nat_mul]
    refine hG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hg'.le)
    rw [add_comm]
    exact (add_le_add_left (exp_le_exp.mpr (by linarith) : exp (-x / 2) ≤ q) 1).trans
      (add_one_le_exp _)
  have hℓ : exp (-s + -q) ≤ exp (-s) * (1 - ε) := by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left hc hγ.le
  have hm' : exp (-s + -s + -q) ≤ exp (-s) ^ 2 * (1 - ε) := by
    rw [exp_add, exp_add, sq]; exact mul_le_mul_of_nonneg_left hc (by positivity)
  have ht := (exp_pos _).trans_le hcost
  refine le_trans ?_ (mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hbase (exp_pos (-3 * exp (-s) * d)).le)
    (pow_le_pow_left₀ (exp_pos _).le hℓ ℓ) (by positivity) (by positivity))
    (pow_le_pow_left₀ (exp_pos _).le hm' m) (by positivity) (by positivity))
    (pow_le_pow_left₀ (exp_pos _).le hcost t) (by positivity) (by positivity))
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
  change (m : ℝ) ≤ p + γ * d at hm
  change 2 * F - 17 * d * q ≤ -3 * γ * d + _ + _ + _ + _
  have hm₁ : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hl₁ : (ℓ : ℝ) ≤ d := by exact_mod_cast hld
  linarith only [hpg, hsq', mul_le_mul_of_nonneg_left hl hs,
    mul_le_mul_of_nonneg_left hm hs, mul_le_mul_of_nonneg_left hm₁ hq.le,
    mul_le_mul_of_nonneg_left hl₁ hq.le, mul_le_mul_of_nonneg_right hγq hd]

/-- Both spectral cases for an arbitrary positive pencil. The determinant and
product are rescaled together; the input weights have no normalization.
`p` bounds both the narrow-color count and the dimension of the large
eigenspace of the average thin projector. -/
theorem forced_pencil_capacity {B H : Fin d → Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → Fin d → ℝ} (hd : 0 < d) (hx : 80 ≤ x) (hs : 0 ≤ s) (hsx : s ≤ x / 100)
    (hB : ∀ i, (B i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε₀ : 0 ≤ ε) (hε : ε ≤ exp (-s / 2) / 2)
    (I : Finset (Fin d)) (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ ≤ 1)
    {F g : ℝ} (hg : 0 ≤ g)
    (hG : exp (2 * F + 2 * g + (d - I.card : ℕ) * x) ≤
      (rowGram v I).det * (1 + exp (-x / 2)) ^ (2 * d)) :
    let a := exp (-x / 8) / d
    let E := univ.filter fun i => (d : ℝ) / 16 < weakCount (hH i).isHermitian a
    let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian a
    ∀ hP : P.IsHermitian,
    let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
    let p := max E.card ℓ
    (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card →
    ((d : ℝ) * exp (-s) ≤ p → 3 * s * p ≤ 2 * g) →
    ∀ z : Fin d → ℝ, (∀ i, 0 < z i) →
      exp (2 * F - 17 * d * exp (-s / 2)) * ∏ i, z i ≤
        (∑ i, z i • (vecMulVec (v i) (v i) + exp (-s) • (H i + B i))).det := by
  intro a E P hP ℓ p hroom hpaid z hz
  let γ := exp (-s)
  let b := exp (-x / 4)
  have hb : 0 < b := exp_pos _
  have hγ : 0 < γ := exp_pos _
  have hγ₁ : γ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hgap₁,hgap₂,hcheap,hcost,hc⟩ := pencil_cutoff_room hd hx hs hsx hε
  have heps : ε < 1 := by linarith only [hc, exp_pos (-exp (-s / 2))]
  obtain ⟨r,hr,w,hw,hw',hn,ht,hclip⟩ := clip_normalization hd z hz E hγ hγ₁ hroom
  let u := fun i => r * z i
  have hu (i) : 0 < u i := mul_pos hr (hz i)
  let M := fun i => vecMulVec (v i) (v i) + γ • (H i + B i)
  let A := ∑ i, u i • M i
  have hA : A.PosSemidef := by
    refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (hu i).le
    have hy : (vecMulVec (v i) (v i)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i)
    exact hy.add (((hH i).add (hB i)).smul hγ.le)
  have hcut : ∃ τ, exp (-x / 2) ≤ τ ∧ τ ≤ 1 ∧
      (weakCount hA.isHermitian τ ≤ ℓ ∨ (8 * weakCount hA.isHermitian τ ≤ d ∧
      d ≤ 2 * (univ.filter fun i => u i < γ * (1 - ε) * τ).card)) := by
    by_cases hsmall : d ≤ 2 * (univ.filter fun i => u i < b).card
    · refine ⟨exp (-x / 5), exp_le_exp.mpr (by linarith), exp_le_one_iff.mpr (by linarith),
        Or.inr ⟨?_, hsmall.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩⟩
      · refine pencil_nonnarrow_cut (v := v) hd hB hH hu hγ ha Eᶜ
          (fun i _ => ⟨(hw' i).1.le, (hw' i).2.1⟩) hn ?_ hgap₁ hA.isHermitian rfl
        intro i hi
        exact not_lt.mp fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, h⟩)
      · exact fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans_le hcheap⟩
    · let S := univ.filter fun i => ¬u i < b
      have hcnt : (univ.filter fun i => u i < b).card + S.card = d := by
        unfold S
        rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
      have hs' : d ≤ 2 * S.card := by omega
      obtain ⟨_, hh⟩ := pencil_many_large_cut hd hB hH hu hγ ha hb S
        (fun _ hi => not_lt.mp (mem_filter.mp hi).2) hs' hgap₂ hA.isHermitian (v := v) rfl
      exact ⟨exp (-x / 2), le_rfl, exp_le_one_iff.mpr (by linarith), Or.inl hh⟩
  obtain ⟨τ,hτ,hτ₁,hcase⟩ := hcut
  have hτ₀ := (exp_pos _).trans_le hτ
  have hdet := clipped_pencil_gain hB hH hsum htr hmass hε₀ heps hu hγ hγ₁ hτ₀.le hτ₁
    E I hv hw ht hA.isHermitian rfl ℓ hcase
  have hℓ : ℓ ≤ p := le_max_right _ _
  have he : (E.card : ℝ) ≤ p := by exact_mod_cast (le_max_left E.card ℓ)
  have hprice := absorb_pencil_price (d := d) (p := p) (ℓ := ℓ) (τ := τ) hs (by linarith)
    hg hpaid (by exact_mod_cast hℓ) ((card_le_univ _).trans_eq (Fintype.card_fin _))
    (hclip.trans (add_le_add_left he _)) ((card_le_univ _).trans_eq (Fintype.card_fin _)) hc
    (hcost.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ
      (sq_nonneg _)) (sub_nonneg.mpr heps.le))) hG
  have hprod : 0 < ∏ i, u i := prod_pos fun i _ => hu i
  have hbound := (le_div_iff₀ hprod).mp (hprice.trans hdet)
  have hscale : A = r • ∑ i, z i • M i := by
    simp only [A, u, Finset.smul_sum, mul_smul]
  rw [hscale, det_smul, Fintype.card_fin] at hbound
  unfold u at hbound
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_left_comm] at hbound
  exact le_of_mul_le_mul_left hbound (pow_pos hr d)

/-- Recover the absolute determinant on the original hulls from the retained
Gram minor. Both moment laws have mass at most one, may differ in each color,
and need only be supported on the hull at positive-weight atoms. -/
theorem forced_determinant_bound {ι κ : Fin d → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (u : ∀ i, ι i → ℝ) (r : ∀ i, ι i → Fin d → ℝ)
    (w : ∀ i, κ i → ℝ) (t : ∀ i, κ i → Fin d → ℝ)
    (K : Fin d → Set (Fin d → ℝ)) {M : ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hw : ∀ i j, 0 ≤ w i j)
    (hu₁ : ∀ i, ∑ j, u i j ≤ 1) (hw₁ : ∀ i, ∑ j, w i j ≤ 1)
    (hr : ∀ i j, 0 < u i j → r i j ∈ K i) (ht : ∀ i j, 0 < w i j → t i j ∈ K i)
    (hM : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, Y i ∈ K i) → |Y.det| ≤ M)
    {B H : Fin d → Matrix (Fin d) (Fin d) ℝ}
    (hrep : ∀ i, H i + B i = rowMoment u r i + rowMoment w t i)
    {v : Fin d → Fin d → ℝ} (hK : ∀ i, v i ∈ K i)
    (hd : 0 < d) (hx : 80 ≤ x) (hs : 0 ≤ s) (hsx : s ≤ x / 100)
    (hB : ∀ i, (B i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε₀ : 0 ≤ ε) (hε : ε ≤ exp (-s / 2) / 2)
    (I : Finset (Fin d)) (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ ≤ 1)
    {F g : ℝ} (hg : 0 ≤ g)
    (hG : exp (2 * F + 2 * g + (d - I.card : ℕ) * x) ≤
      (rowGram v I).det * (1 + exp (-x / 2)) ^ (2 * d)) :
    let a := exp (-x / 8) / d
    let E := univ.filter fun i => (d : ℝ) / 16 < weakCount (hH i).isHermitian a
    let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian a
    ∀ hP : P.IsHermitian,
    let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
    let p := max E.card ℓ
    (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card →
    ((d : ℝ) * exp (-s) ≤ p → 3 * s * p ≤ 2 * g) →
    exp (F - 10 * d * exp (-s / 2)) ≤ M := by
  intro a E P hP ℓ p hroom hpaid
  have hcap := forced_pencil_capacity hd hx hs hsx hB hH hsum htr hmass hε₀ hε I hv
    hg hG hP hroom hpaid
  let q := exp (-s / 2)
  have hq : 0 < q := exp_pos _
  have hq₁ : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hsq : q * q = exp (-s) := by
    unfold q
    rw [← exp_add]; congr 1; ring
  let W : ∀ i, ι i ⊕ κ i → ℝ := fun i j => q * Sum.elim (u i) (w i) j
  let V : ∀ i, ι i ⊕ κ i → Fin d → ℝ := fun i => Sum.elim (r i) (t i)
  have hW (i j) : 0 ≤ W i j := by
    cases j with
    | inl j => exact mul_nonneg hq.le (hu i j)
    | inr j => exact mul_nonneg hq.le (hw i j)
  have hV (i j) (hj : 0 < W i j) : V i j ∈ K i := by
    cases j with
    | inl j => exact hr i j (pos_of_mul_pos_right hj hq.le)
    | inr j => exact ht i j (pos_of_mul_pos_right hj hq.le)
  have hmass' (i) : ∑ j, W i j ≤ 2 * q := by
    simp only [W, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hu₁ i) hq.le, mul_le_mul_of_nonneg_left (hw₁ i) hq.le]
  have hW' (i) : q • rowMoment W V i = exp (-s) • (H i + B i) := by
    rw [hrep, ← hsq]
    simp only [rowMoment, Fintype.sum_sum_type, W, V, Sum.elim_inl, Sum.elim_inr,
      Finset.smul_sum, smul_add, mul_smul]
  have hrec := determinant_recovery v W V K hK hW hV hq hq₁ hmass' hM
    (L := exp (2 * F - 17 * d * q)) (by
      intro z hz
      simp_rw [hW']
      exact hcap z hz)
  have hmassExp : (1 + 2 * q) ^ d ≤ exp (d * (2 * q)) := by
    rw [exp_nat_mul, add_comm]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (Matrix.of v) hK)
  apply le_of_sq_le_sq _ hM₀
  apply le_of_mul_le_mul_left _ (exp_pos (d * (2 * q)))
  refine le_trans ?_ (hrec.trans (mul_le_mul_of_nonneg_right hmassExp (sq_nonneg M)))
  change exp _ * exp (F - 10 * d * q) ^ 2 ≤ _
  rw [sq, ← exp_add, ← exp_add, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end PachSelection
