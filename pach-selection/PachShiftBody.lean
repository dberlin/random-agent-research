module

public import PachFiber
public import PachUpperSimplex

/-! # Centered truncated shift simplex

We truncate all `k+1` coordinates, including the slack. In centered coordinates
exchanging one coordinate with the slack is a linear involution, so no Jacobian
or barycenter error is lost to the truncation. -/

@[expose] public section
namespace PachSelection

open MeasureTheory Finset Metric WithLp
open scoped Pointwise

noncomputable section

variable {ι : Type*} [Fintype ι] {a c : ℝ}

private def shiftSlice (ι : Type*) [Fintype ι] (a c : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | (∀ j, z j ∈ Set.Icc (a - c) a) ∧ -(∑ j, z j) ∈ Set.Icc (a - c) a}

private theorem shiftSlice_compact : IsCompact (shiftSlice ι a c) := by
  let T := EuclideanSpace.equiv ι ℝ
  have h : IsCompact {z : EuclideanSpace ℝ ι | ∀ j, z j ∈ Set.Icc (a - c) a} := by
    have hc := T.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc (a := fun _ : ι => a - c) (b := fun _ => a))
    refine hc.of_isClosed_subset ?_ ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply _ _ j)
    · intro z hz
      exact ⟨fun j => (hz j).1, fun j => (hz j).2⟩
  have hs : Continuous (fun z : EuclideanSpace ℝ ι => -(∑ j, z j)) := by fun_prop
  exact h.inter_right (isClosed_Icc.preimage hs)

private theorem shiftSlice_convex : Convex ℝ (shiftSlice ι a c) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨fun j => convex_Icc (a - c) a (hx.1 j) (hy.1 j) hp hq hpq, ?_⟩
  have h := convex_Icc (𝕜 := ℝ) (a - c) a hx.2 hy.2 hp hq hpq
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, neg_add, mul_neg] using h

private theorem shiftSlice_interior (ha : 0 < a) (hac : a < c) :
    (0 : EuclideanSpace ℝ ι) ∈ interior (shiftSlice ι a c) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    {z | (∀ j, z j ∈ Set.Ioo (a - c) a) ∧ -(∑ j, z j) ∈ Set.Ioo (a - c) a}
  have hopen : IsOpen S := by
    have hi : IsOpen {z : EuclideanSpace ℝ ι | ∀ j, z j ∈ Set.Ioo (a - c) a} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (PiLp.continuous_apply _ _ j)
    have hs : Continuous (fun z : EuclideanSpace ℝ ι => -(∑ j, z j)) := by fun_prop
    exact hi.inter (isOpen_Ioo.preimage hs)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ S := by simp [S, ha, hac]
  have hsub : S ⊆ shiftSlice ι a c := fun _ hz =>
    ⟨fun j => Set.Ioo_subset_Icc_self (hz.1 j), Set.Ioo_subset_Icc_self hz.2⟩
  exact interior_maximal hsub hopen h0

section
variable [DecidableEq ι]

private def slackSwap (j : ι) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun z := toLp 2 (Function.update (ofLp z) j (-(∑ i, z i)))
  map_add' x y := by
    ext i
    by_cases hi : i = j <;> simp [Function.update_apply, hi, sum_add_distrib, add_comm]
  map_smul' r x := by
    ext i
    by_cases hi : i = j <;> simp [Function.update_apply, hi, ← mul_sum]

private theorem slackSwap_apply (j : ι) (z : EuclideanSpace ℝ ι) (i : ι) :
    slackSwap j z i = if i = j then -(∑ l, z l) else z i := Function.update_apply ..

private theorem slackSwap_sum (j : ι) (z : EuclideanSpace ℝ ι) :
    -(∑ i, slackSwap j z i) = z j := by
  change -(∑ i, Function.update (ofLp z) j (-(∑ l, z l)) i) = _
  rw [sum_update_of_mem (mem_univ j), ← erase_eq, ← sum_erase_add _ _ (mem_univ j)]
  abel

private theorem slackSwap_involutive (j : ι) : Function.Involutive (slackSwap j) := by
  intro z
  ext i
  rw [slackSwap_apply, slackSwap_sum, slackSwap_apply]
  split <;> simp_all

private theorem slackSwap_preserving (j : ι) : MeasurePreserving (slackSwap j) := by
  have hcomp : (slackSwap j).comp (slackSwap j) = LinearMap.id :=
    LinearMap.ext (slackSwap_involutive j)
  have hs : (LinearMap.det (slackSwap j)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hd : |LinearMap.det (slackSwap j)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  refine ⟨(slackSwap j).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (abs_pos.mp (by rw [hd]; norm_num)),
    abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul]

private theorem slackSwap_slice (j : ι) :
    slackSwap j ⁻¹' shiftSlice ι a c = shiftSlice ι a c := by
  have h (z) (hz : z ∈ shiftSlice ι a c) : slackSwap j z ∈ shiftSlice ι a c := by
    refine ⟨fun i => ?_, by rw [slackSwap_sum]; exact hz.1 j⟩
    rw [slackSwap_apply]
    split
    · exact hz.2
    · exact hz.1 i
  ext z
  exact ⟨fun hz => (slackSwap_involutive j z) ▸ h _ hz, h z⟩

private theorem shiftSlice_centered : (∫ z in shiftSlice ι a c, z ∂volume) = 0 := by
  let Q := shiftSlice ι a c
  let m := ∫ z in Q, z ∂volume
  have hQ : IsCompact Q := shiftSlice_compact
  have hi : Integrable (fun z => z) (volume.restrict Q) :=
    continuous_id.continuousOn.integrableOn_compact hQ
  have hfixed (j : ι) : slackSwap j m = m := by
    have hp := (slackSwap_preserving j).restrict_preimage hQ.measurableSet
    unfold Q at hp
    rw [slackSwap_slice] at hp
    let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
      ⟨⟨slackSwap j, slackSwap j, slackSwap_involutive j, slackSwap_involutive j⟩,
        hp.measurable, hp.measurable⟩
    exact ((slackSwap j).toContinuousLinearMap.integral_comp_comm hi).symm.trans
      (hp.integral_comp e.measurableEmbedding (fun z => z))
  have hj (j : ι) : m j = -(∑ l, m l) := by
    simpa only [slackSwap_apply, ite_true] using (congrArg (fun z : EuclideanSpace ℝ ι => z j)
      (hfixed j)).symm
  have hs : ∑ j, m j = 0 := by
    have he : ∑ j, m j = ∑ _j : ι, -(∑ l, m l) := sum_congr rfl fun j _ => hj j
    rw [sum_const, card_univ, nsmul_eq_mul] at he
    apply (mul_eq_zero.mp (show ((Fintype.card ι : ℝ) + 1) * (∑ j, m j) = 0 by linarith)).resolve_left
    positivity
  change m = 0
  ext j
  rw [hj, hs, neg_zero]
  rfl

end

variable {k : ℕ} {b : ℝ}

private def fullShiftSimplex (k : ℕ) (b : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ b}

private theorem fullShiftSimplex_compact (k : ℕ) (b : ℝ) : IsCompact (fullShiftSimplex k b) := by
  have hnonneg : IsClosed {x : Fin k → ℝ | ∀ j, 0 ≤ x j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hsum : Continuous (fun x : Fin k → ℝ => ∑ j, x j) := by fun_prop
  have hclosed : IsClosed (fullShiftSimplex k b) :=
    hnonneg.inter (isClosed_le hsum continuous_const)
  refine (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ => b)).of_isClosed_subset hclosed ?_
  intro x hx
  exact ⟨hx.1, fun j => (single_le_sum (f := x) (fun i _ => hx.1 i) (mem_univ j)).trans hx.2⟩

/-- Every discarded cap fits a translate of the simplex of radius `b-c`;
the slack cap is that smaller simplex itself. -/
private theorem simplex_caps_volume (e : ι ≃ Fin k) (ha : ((k : ℝ) + 1) * a = b)
    (hb : 0 ≤ b) (hc : c ≤ b) :
    b ^ k / (k.factorial : ℝ) ≤ volume.real (shiftSlice ι a c) +
      ((k : ℝ) + 1) * ((b - c) ^ k / (k.factorial : ℝ)) := by
  let S := fullShiftSimplex k (b - c)
  let T := fun x : Fin k → ℝ => toLp 2 (fun j : ι => a + -x (e j))
  let Q := shiftSlice ι a c
  let F := fun i : Fin k => (fun x : Fin k → ℝ => x - Pi.single i c) ⁻¹' S
  have hT : MeasurePreserving T := by
    have hr : MeasurePreserving (fun x : Fin k → ℝ => fun j : ι => x (e j)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure ℝ)) e).symm
    exact (PiLp.volume_preserving_toLp ι).comp
      ((measurePreserving_add_left volume (fun _ : ι => a)).comp
        ((Measure.measurePreserving_neg volume).comp hr))
  have hQ : IsCompact Q := shiftSlice_compact
  have hS : IsCompact S := fullShiftSimplex_compact _ _
  have hF : IsCompact (⋃ i, F i) := isCompact_iUnion fun i =>
    (Homeomorph.subRight (Pi.single i c : Fin k → ℝ)).isClosedEmbedding.isCompact_preimage hS
  have hcover : fullShiftSimplex k b ⊆ (T ⁻¹' Q) ∪ S ∪ ⋃ i, F i := by
    intro x hx
    by_cases hslack : ∑ j, x j ≤ b - c
    · exact Or.inl (Or.inr ⟨hx.1, hslack⟩)
    by_cases hcap : ∀ i, x i ≤ c
    · left; left
      change T x ∈ Q
      refine ⟨fun j => ?_, ?_⟩
      · change a + -x (e j) ∈ Set.Icc (a - c) a
        exact ⟨by linarith [hcap (e j)], by linarith [hx.1 (e j)]⟩
      · have hcard : Fintype.card ι = k := by simpa using Fintype.card_congr e
        change -(∑ j, (a + -x (e j))) ∈ Set.Icc (a - c) a
        rw [sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, sum_neg_distrib,
          e.sum_comp x]
        exact ⟨by linarith, by linarith [hx.2]⟩
    · push Not at hcap
      obtain ⟨i, hi⟩ := hcap
      right
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change x - Pi.single i c ∈ S
      constructor
      · intro j
        by_cases hji : j = i
        · subst j; simpa using sub_nonneg.mpr hi.le
        · simpa [Pi.single_apply, hji] using hx.1 j
      · simp only [Pi.sub_apply, sum_sub_distrib, Pi.single_apply, sum_ite_eq', mem_univ, ite_true]
        exact sub_le_sub hx.2 le_rfl
  have hvQ : volume (T ⁻¹' Q) = volume Q := hT.measure_preimage hQ.measurableSet.nullMeasurableSet
  have hvF (i : Fin k) : volume.real (F i) = volume.real S := by
    rw [Measure.real_def, Measure.real_def]
    exact congrArg ENNReal.toReal ((measurePreserving_sub_right volume (Pi.single i c)).measure_preimage
      hS.measurableSet.nullMeasurableSet)
  have hfin : volume (T ⁻¹' Q) < ⊤ := by rw [hvQ]; exact hQ.measure_lt_top
  have hvol := measureReal_mono (μ := volume) hcover
    (measure_union_lt_top (measure_union_lt_top hfin hS.measure_lt_top) hF.measure_lt_top).ne
  have hvol' := hvol.trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le F)))
  have hq : volume.real (T ⁻¹' Q) = volume.real Q := congrArg ENNReal.toReal hvQ
  have hs : volume.real S = (b - c) ^ k / (k.factorial : ℝ) :=
    coeff_simplex_volume_scaled k (b - c) (sub_nonneg.mpr hc)
  have hb' : volume.real (fullShiftSimplex k b) = b ^ k / (k.factorial : ℝ) :=
    coeff_simplex_volume_scaled k b hb
  simp only [hvF, hq, hs, hb', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvol'
  exact hvol'.trans_eq (by unfold Q; ring)

/-- A compact centered shift body with the one-sided sum bound used by
trimming. The dimension in the coordinate and Euclidean bounds is `k+1`,
while the Lebesgue volume is `k`-dimensional. -/
theorem exists_shift_body {k : ℕ} (hk : 1 ≤ k) (i : Fin (k+1)) {b L : ℝ}
    (hb : 0 < b) (hl : 1 < L) (hL : L ≤ (k : ℝ) + 1)
    (htail : ((k : ℝ) + 1) * (1 - L / ((k : ℝ) + 1)) ^ k ≤ 1 / 2) :
    ∃ Q : Set (ShiftSpace i), IsCompact Q ∧ Convex ℝ Q ∧ 0 ∈ interior Q ∧
      (∫ z in Q, z ∂volume) = 0 ∧ Q ⊆ closedBall 0 (b * L / √((k : ℝ) + 1)) ∧
      (∀ z ∈ Q, (∀ j, |z j| ≤ b * L / ((k : ℝ) + 1) ∧ z j ≤ b / ((k : ℝ) + 1)) ∧
        -(b / ((k : ℝ) + 1)) ≤ ∑ j, z j) ∧
      b ^ k / (2 * (k.factorial : ℝ)) ≤ volume.real Q := by
  let J := {j : Fin (k+1) // j ≠ i}
  have hcard : Fintype.card J = k := by
    change Fintype.card {j : Fin (k+1) // ¬ j = i} = k
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  let d : ℝ := (k : ℝ) + 1
  let a := b / d
  let c := b * L / d
  have hd : 0 < d := add_pos (show 0 < (k : ℝ) by exact_mod_cast hk) zero_lt_one
  have hL0 := zero_lt_one.trans hl
  have ha : 0 < a := div_pos hb hd
  have hac : a < c := div_lt_div_of_pos_right (by nlinarith) hd
  have hcb : c ≤ b := (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hL hb.le)
  have hcoord (z : ShiftSpace i) (hz : z ∈ shiftSlice J a c) (j : J) :
      |z j| ≤ c ∧ z j ≤ a := by
    obtain ⟨h₁, h₂⟩ := hz.1 j
    exact ⟨abs_le.mpr ⟨by linarith, h₂.trans hac.le⟩, h₂⟩
  refine ⟨shiftSlice J a c, shiftSlice_compact, shiftSlice_convex, shiftSlice_interior ha hac,
    shiftSlice_centered, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, dist_zero_right]
    change ‖z‖ ≤ b * L / √d
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ = ∑ j : J, |z j| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs]
        rfl
      _ ≤ ∑ _j : J, c ^ 2 := sum_le_sum fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hcoord z hz j).1 _
      _ ≤ d * c ^ 2 := by
        rw [sum_const, card_univ, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
      _ = _ := by
        rw [div_pow (b * L) (√d), Real.sq_sqrt hd.le]
        unfold c
        field_simp
  · intro z hz
    exact ⟨hcoord z hz, neg_le.mp hz.2.2⟩
  · have hda : d * a = b := by unfold a; field_simp
    have hv := simplex_caps_volume (Fintype.equivFinOfCardEq hcard) hda hb.le hcb
    rw [show b - c = b * (1 - L / d) by unfold c; ring, mul_pow] at hv
    have hc := mul_le_mul_of_nonneg_right htail (show 0 ≤ b ^ k / (k.factorial : ℝ) by positivity)
    change d * (1 - L / d) ^ k * _ ≤ _ at hc
    rw [show b ^ k / (2 * (k.factorial : ℝ)) = 1 / 2 * (b ^ k / (k.factorial : ℝ)) by ring]
    change b ^ k / (k.factorial : ℝ) ≤ volume.real (shiftSlice J a c) + d * _ at hv
    simp only [div_eq_mul_inv] at hv hc ⊢
    linarith only [hv, hc]

end
end PachSelection
