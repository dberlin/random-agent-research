module

public import PachLossMoment
public import PachLossRadial

/-! # Joint optimality in the orthonormal determinant-loss example

On the orbit and in the interior of the simplices, compare weights by a
positive multiplier. Its log depends additively on the sampled indices, so
only the marginals of the tilted law matter. Extend the resulting inequality
for the objective itself to the closed feasible set.
-/

@[expose] public section

namespace PachSelection
open Finset Matrix Real

/-- Jensen under the tilted law controls the denominator. Only the multiplier
is logged, so individual initial and competing weights may vanish together. -/
private theorem balancePhi_multiplier_le {α : Type*} [Fintype α] {p w f : α → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hz : 0 < ∑ j, w j) (hf : ∀ j, 0 < f j)
    (he : (∑ j, p j * log (f j)) = ∑ j, w j / (∑ k, w k) * log (f j))
    (hle : (∑ j, p j * log (f j)) ≤ 0) :
    balancePhi p (fun j => f j * w j) ≤ balancePhi p w := by
  have hz' : 0 < ∑ j, f j * w j := by
    obtain ⟨j, hj, h⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hz
    exact sum_pos' (fun k _ => mul_nonneg (hf k).le (hw k)) ⟨j, hj, mul_pos (hf j) h⟩
  have hsum : (∑ j, w j / (∑ k, w k)) = 1 := by rw [← Finset.sum_div, div_self hz.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := f)
    (fun j _ => div_nonneg (hw j) hz.le) hsum (fun j _ => hf j)
  simp only [smul_eq_mul, ← he] at hj
  have hmean : (∑ j, w j / (∑ k, w k) * f j) = (∑ j, f j * w j) / ∑ k, w k := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div, mul_comm]
  rw [hmean] at hj
  have hprod : (∏ j, f j ^ (2 * p j)) ≤ (∑ j, f j * w j) / ∑ k, w k := by
    apply (log_le_log_iff (prod_pos fun j _ => rpow_pos_of_pos (hf j) (2 * p j))
      (div_pos hz' hz)).mp
    rw [log_prod (fun j _ => (rpow_pos_of_pos (hf j) (2 * p j)).ne')]
    simp_rw [log_rpow (hf _), mul_assoc, ← Finset.mul_sum]
    linarith
  rw [balancePhi, balancePhi, div_le_div_iff₀ hz' hz]
  simp_rw [Real.mul_rpow (hf _).le (hw _)]
  rw [prod_mul_distrib, mul_right_comm]
  have ha := (le_div_iff₀ hz).mp hprod
  exact (mul_le_mul_of_nonneg_right ha
    (prod_nonneg fun j _ => Real.rpow_nonneg (hw j) (2 * p j))).trans_eq (mul_comm _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {p q : ∀ i, κ i → ℝ} {V : ∀ i, κ i → ι → ℝ}

private theorem log_multiplier_expectation [∀ i, DecidableEq (κ i)]
    {m f : (∀ i, κ i) → ℝ} {c : ℝ} {g : ∀ i, κ i → ℝ}
    (hs : ∑ J, m J = 1)
    (hm : ∀ i j, (∑ J ∈ univ.filter (fun J : ∀ k, κ k => J i = j), m J) = p i j)
    (hf : ∀ J, log (f J) = c - ∑ i, g i (J i)) :
    (∑ J, m J * log (f J)) = c - ∑ i, ∑ j, p i j * g i j := by
  simp_rw [hf, mul_sub, Finset.mul_sum]
  rw [sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise univ (fun J : ∀ k, κ k => J i)]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← hm i j, Finset.sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

omit [Fintype ι] [DecidableEq ι] in
private theorem probability_log_ratio_le (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hq : ∀ i j, 0 < q i j) (ht : ∀ i, ∑ j, q i j = 1) (i : ι) :
    (∑ j, p i j * log (q i j / p i j)) ≤ 0 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := fun j => q i j / p i j)
    (fun j _ => (hp i j).le) (hs i) (fun j _ => div_pos (hq i j) (hp i j))
  have he (j) : p i j * (q i j / p i j) = q i j := by
    rw [mul_comm, div_mul_cancel₀ _ (hp i j).ne']
  simpa only [smul_eq_mul, he, ht, log_one] using h

/-- For positive laws the multiplier is `det P / ∏ tᵢ`, where `tᵢ` combines
row normalization and the reciprocal probability ratio. -/
private theorem joint_frameAction_le [∀ i, DecidableEq (κ i)]
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1) (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hiso : ∑ i, frameMoment (p i) (V i) = 1) (hz : 0 < ∑ J, frameWeight p V J)
    (hm : ∀ i j, (∑ J ∈ univ.filter (fun J : ∀ k, κ k => J i = j),
      frameWeight p V J / (∑ K, frameWeight p V K)) = p i j)
    {T : Matrix ι ι ℝ} (hT : IsUnit T) (hq : ∀ i j, 0 < q i j) (ht : ∀ i, ∑ j, q i j = 1) :
    balancePhi (fun J : ∀ i, κ i => ∏ i, p i (J i)) (frameWeight q (frameAction T V)) ≤
      balancePhi (fun J : ∀ i, κ i => ∏ i, p i (J i)) (frameWeight p V) := by
  let P := T * Tᵀ
  have hps : P.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose T
  have hd : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hT)
  have hdet : P.det = T.det ^ 2 := by unfold P; rw [det_mul, det_transpose, sq]
  have hP : P.PosDef := hps.posDef_iff_det_ne_zero.mpr (by rw [hdet]; exact pow_ne_zero 2 hd)
  let a := fun i j => frameFactor P (V i j)
  let t := fun i j => p i j * a i j / q i j
  let f := fun J : ∀ i, κ i => P.det / ∏ i, t i (J i)
  have ha (i j) : 0 < a i j := frameFactor_pos hP (by
    intro h
    simpa [h] using hV i j)
  have htp (i j) : 0 < t i j := div_pos (mul_pos (hp i j) (ha i j)) (hq i j)
  have hf (J) : 0 < f J := div_pos hP.det_pos (prod_pos fun i _ => htp i _)
  have hw : frameWeight q (frameAction T V) = fun J => f J * frameWeight p V J := by
    funext J
    let D := Matrix.of fun i => V i (J i)
    have he : (Matrix.of fun i => frameAction T V i (J i)) =
        diagonal (fun i => (√(a i (J i)))⁻¹) * D * T := by
      rw [Matrix.mul_assoc]
      ext i j
      rw [diagonal_mul, of_apply, frameAction, frameRow, Pi.smul_apply, smul_eq_mul]
      dsimp only [a]
      rw [frameFactor_eq (show T * Tᵀ = P from rfl)]
      rfl
    have heq (i j) : p i j * a i j / t i j = q i j := by
      rw [show t i j = p i j * a i j / q i j from rfl, div_div_eq_mul_div,
        mul_comm, mul_div_cancel_right₀ _ (mul_pos (hp i j) (ha i j)).ne']
    rw [frameWeight, he, show f J = P.det / ∏ i, t i (J i) from rfl, hdet]
    simpa only [heq, frameWeight] using weightedDet_rescale D T (fun i => p i (J i))
      (fun i => a i (J i)) (fun i => t i (J i)) (fun i => ha i _)
  have hlog (J) : log (f J) = log P.det - ∑ i, log (t i (J i)) := by
    rw [show f J = P.det / ∏ i, t i (J i) from rfl,
      log_div hP.det_pos.ne' (prod_pos fun i _ => htp i (J i)).ne',
      log_prod (fun i _ => (htp i (J i)).ne')]
  have he := log_multiplier_expectation (g := fun i j => log (t i j))
    (sum_frameProduct hs) (sum_frameProduct_fiber hs) hlog
  have hnorm : (∑ J, frameWeight p V J / (∑ K, frameWeight p V K)) = 1 := by
    rw [← Finset.sum_div, div_self hz.ne']
  rw [hw]
  refine balancePhi_multiplier_le (fun J => mul_nonneg
    (prod_nonneg fun i _ => (hp i (J i)).le) (sq_nonneg _)) hz hf
    (he.trans (log_multiplier_expectation (g := fun i j => log (t i j)) hnorm hm hlog).symm) ?_
  rw [he, sub_nonpos]
  refine (radial_log_det_le hV (fun i j => (hp i j).le) hiso hP).trans ?_
  refine sum_le_sum fun i _ => ?_
  have htlog (j) : log (t i j) = log (a i j) - log (q i j / p i j) := by
    unfold t
    rw [log_div (mul_pos (hp i j) (ha i j)).ne' (hq i j).ne',
      log_mul (hp i j).ne' (ha i j).ne', log_div (hq i j).ne' (hp i j).ne']
    ring
  simp_rw [htlog, mul_sub, sum_sub_distrib]
  simpa only [sub_zero] using sub_le_sub_left (probability_log_ratio_le hp hs hq ht i)
    (∑ j, p i j * log (a i j))

/-- Aggregate isotropy and equality of the tilted and prior one-color
marginals suffice for joint global optimality, including boundary laws and
limiting configurations. -/
theorem balancePhi_joint_max_of_marginals [∀ i, DecidableEq (κ i)]
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1) (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hiso : ∑ i, frameMoment (p i) (V i) = 1) (hz : 0 < ∑ J, frameWeight p V J)
    (hm : ∀ i j, (∑ J ∈ univ.filter (fun J : ∀ k, κ k => J i = j),
      frameWeight p V J / (∑ K, frameWeight p V K)) = p i j) :
    IsMaxOn (fun z => balancePhi (fun J : ∀ i, κ i => ∏ i, p i (J i)) (frameWeight z.2 z.1))
      (closure (frameOrbit V) ×ˢ frameLaws κ) (V, p) := by
  let L := {q | q ∈ frameLaws κ ∧ ∀ i j, 0 < q i j}
  have hL : closure L = frameLaws κ := by
    refine Set.Subset.antisymm (closure_minimal (fun _ h => h.1) isCompact_frameLaws.isClosed) ?_
    intro q hq
    have hseg : openSegment ℝ p q ⊆ L := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hpos (i j) : 0 < (a • p + b • q) i j :=
        add_pos_of_pos_of_nonneg (mul_pos ha (hp i j)) (mul_nonneg hb.le ((hq i).1 j))
      refine ⟨fun i => ⟨fun j => (hpos i j).le, ?_⟩, hpos⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum,
        hs, (hq i).2, mul_one, hab]
    exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ..))
  let W := fun z : (∀ i, κ i → ι → ℝ) × (∀ i, κ i → ℝ) => frameWeight z.2 z.1
  let r := fun J : ∀ i, κ i => ∏ i, p i (J i)
  have hmax : IsMaxOn (fun z => balancePhi r (W z)) (frameOrbit V ×ˢ L) (V, p) := by
    rintro ⟨Y, q⟩ h
    obtain ⟨T, hT, rfl⟩ : Y ∈ frameOrbit V := h.1
    exact joint_frameAction_le hV hp hs hiso hz hm hT h.2.2 (fun i => (h.2.1 i).2)
  have hc : ContinuousOn (fun z => balancePhi r (W z)) (closure (frameOrbit V ×ˢ L)) := by
    rw [closure_prod_eq, hL]
    have hr (J) : 0 < r J := prod_pos fun i _ => hp i _
    refine (continuousOn_balancePhi hr (sum_frameProduct hs) (K := {w | ∀ J, 0 ≤ w J})
      (fun _ h => h)).comp continuous_frameWeight.continuousOn ?_
    intro z h J
    exact mul_nonneg (prod_nonneg fun i _ => (h.2 i).1 (J i)) (sq_nonneg _)
  have h := hmax.closure hc
  rw [closure_prod_eq, hL] at h
  exact h

/-- The original uniform orthonormal configuration itself attains the maximum
of the joint objective. The value is positive exactly when every transversal
is nonsingular; no nonsingularity assumption is needed for maximality. -/
theorem orthonormal_frame_joint_max {d : ℕ} (hd : 0 < d) {p : Fin d → Fin d → ℝ}
    {X : Fin d → Fin d → Fin d → ℝ} (hp : ∀ i j, p i j = (d : ℝ)⁻¹)
    (hX : ∀ i, Matrix.of (X i) * (Matrix.of (X i))ᵀ = 1) :
    (X, p) ∈ closure (frameOrbit X) ×ˢ frameLaws (fun _ : Fin d => Fin d) ∧
    IsMaxOn (fun z => balancePhi (fun J : Fin d → Fin d => ∏ i, p i (J i)) (frameWeight z.2 z.1))
      (closure (frameOrbit X) ×ˢ frameLaws (fun _ : Fin d => Fin d)) (X, p) ∧
    (0 < balancePhi (fun J : Fin d → Fin d => ∏ i, p i (J i)) (frameWeight p X) ↔
      ∀ J : Fin d → Fin d, (Matrix.of fun i => X i (J i)).det ≠ 0) := by
  have hp' (i j) : 0 < p i j := by rw [hp]; positivity
  have hs (i) : ∑ j, p i j = 1 := by
    simp only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hu (i j) : X i j ⬝ᵥ X i j = 1 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) (hX i)
    simpa only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply_eq, dotProduct] using h
  obtain ⟨hA, hz, _, _, hm⟩ := orthonormal_frame_moments hd hp hX
  have hiso : ∑ i, frameMoment (p i) (X i) = 1 := by
    simp_rw [hA, ← Finset.sum_smul]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity : (d : ℝ) ≠ 0), one_smul]
  refine ⟨⟨subset_closure (self_mem_frameOrbit hu), fun i => ⟨fun j => (hp' i j).le, hs i⟩⟩,
    balancePhi_joint_max_of_marginals hu hp' hs hiso (hz.symm ▸ determinantFloor_pos hd) hm, ?_⟩
  have hr (J : Fin d → Fin d) : 0 < ∏ i, p i (J i) := prod_pos fun i _ => hp' i _
  let _ : Nonempty (Fin d → Fin d) := ⟨id⟩
  rw [balancePhi_pos_iff (w := frameWeight p X) hr (fun J => mul_nonneg (hr J).le (sq_nonneg _))]
  constructor
  · intro h J hzero
    apply (h J).ne'
    simp [frameWeight, hzero]
  · exact fun h J => mul_pos (hr J) (sq_pos_of_ne_zero (h J))

#check balancePhi_joint_max_of_marginals
#print axioms balancePhi_joint_max_of_marginals
#check orthonormal_frame_joint_max
#print axioms orthonormal_frame_joint_max

end PachSelection

end
