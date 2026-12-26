module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-! Finite packing at one cut. The state space includes the initial and
absorbing coordinates. One pair applies the left map and then the right map. -/

@[expose] public section
namespace QuantumSpaceGap
open Module Metric MeasureTheory
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acceptance after `K` excursion pairs, including the initial traversal. -/
def excursionScore (start : E) (accept : E →L[ℝ] ℝ) (K : ℕ) (L R : E →L[ℝ] E) : ℝ :=
  accept (((R * L) ^ K) start)

/-- With a common right side, changing the left map costs at most its
operator-norm difference once per pair. -/
theorem excursion_gap_le {start : E} {accept : E →L[ℝ] ℝ} {L L' R : E →L[ℝ] E}
    (hs : ‖start‖ ≤ 1) (ha : ‖accept‖ ≤ 1) (hl : ‖L‖ ≤ 1) (hl' : ‖L'‖ ≤ 1)
    (hr : ‖R‖ ≤ 1) (K : ℕ) :
    |excursionScore start accept K L R - excursionScore start accept K L' R| ≤
      K * ‖L - L'‖ := by
  have contract {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (v : E) : ‖A v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using A.le_of_opNorm_le hA v
  have states (k : ℕ) : ‖((R * L') ^ k) start‖ ≤ 1 ∧
      ‖((R * L) ^ k) start - ((R * L') ^ k) start‖ ≤ k * ‖L - L'‖ := by
    induction k with
    | zero => simp [hs]
    | succ k ih =>
      let u := ((R * L) ^ k) start
      let v := ((R * L') ^ k) start
      simp only [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
      refine ⟨(contract hr _).trans ((contract hl' _).trans ih.1), ?_⟩
      rw [← map_sub]
      apply (contract hr _).trans
      calc
        ‖L u - L' v‖ = ‖L (u - v) + (L - L') v‖ := by
          rw [map_sub, sub_apply, sub_add_sub_cancel]
        _ ≤ ‖L (u - v)‖ + ‖(L - L') v‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((contract hl _).trans ih.2)
          (((L - L').le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) ih.1))
  unfold excursionScore
  rw [← Real.norm_eq_abs, ← map_sub]
  simpa only [one_mul] using accept.le_of_opNorm_le_of_le ha (states K).2

/-- A diagonal versus crossed acceptance gap forces separation of the two
left maps, regardless of any time bound on the crossed input. -/
theorem excursion_separation {start : E} {accept : E →L[ℝ] ℝ} {L L' R : E →L[ℝ] E}
    {K : ℕ} {η : ℝ} (hK : 0 < K) (hs : ‖start‖ ≤ 1) (ha : ‖accept‖ ≤ 1)
    (hl : ‖L‖ ≤ 1) (hl' : ‖L'‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    (gap : η / 2 ≤ excursionScore start accept K L R - excursionScore start accept K L' R) :
    η / (2 * K) ≤ dist L L' := by
  rw [dist_eq_norm, ← div_div, div_le_iff₀ (by positivity : 0 < (K : ℝ)), mul_comm]
  exact gap.trans ((le_abs_self _).trans (excursion_gap_le hs ha hl hl' hr K))

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Open balls allow equality at the separation threshold. Work with the
Borel measure locally so no measurable-space structure is required of `E`. -/
private theorem unit_ball_packing (f : ι → E) {r : ℝ} (hr : 0 < r)
    (unit : ∀ i, ‖f i‖ ≤ 1) (sep : ∀ i j, i ≠ j → r + r ≤ dist (f i) (f j)) :
    (Fintype.card ι : ℝ) ≤ (1 + 1 / r) ^ finrank ℝ E := by
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have pos : 0 < μ.real (ball 0 r) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = μ.real (⋃ i, ball (f i) r) := by
      rw [measureReal_iUnion_fintype (fun i j hij => ball_disjoint_ball (sep i j hij))
        (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)]
      simp [Measure.addHaar_real_ball_center μ]
    _ ≤ μ.real (ball 0 ((1 + 1 / r) * r)) := by
      apply measureReal_mono _ measure_ball_lt_top.ne
      apply Set.iUnion_subset
      intro i
      apply ball_subset_ball'
      rw [dist_zero_right, add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
      exact add_le_add_right (unit i) _
    _ = _ := by
      have hc : 0 < 1 + 1 / r := by positivity
      rw [measureReal_def, Measure.addHaar_ball_mul_of_pos μ 0 hc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc.le _), measureReal_def]

/-- Lemma 4 at the common truncation. Index by the cheap inputs only. Their
retained diagonal advantage is at least `η / 2`; on a cross, the right map
still belongs to the suffix index. The dimension counts all state coordinates. -/
theorem excursion_packing (L R : ι → E →L[ℝ] E) (start : E) (accept : E →L[ℝ] ℝ)
    {K : ℕ} {ε η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hl : ∀ i, ‖L i‖ ≤ 1) (hr : ∀ i, ‖R i‖ ≤ 1) (hs : ‖start‖ ≤ 1) (ha : ‖accept‖ ≤ 1)
    (diag : ∀ i, ε + η / 2 ≤ excursionScore start accept K (L i) (R i))
    (cross : ∀ i j, i ≠ j → excursionScore start accept K (L i) (R j) ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 4 * K / η) ^ (finrank ℝ E ^ 2) := by
  let r := η / (4 * K)
  have pos : 0 < r := by unfold r; positivity
  have sep (i j : ι) (ne : i ≠ j) : r + r ≤ dist (L i) (L j) := by
    have twice : r + r = η / (2 * K) := by unfold r; field_simp; ring
    rw [twice]
    apply excursion_separation hK hs ha (hl i) (hl j) (hr i)
    exact le_sub_iff_add_le'.mpr ((add_le_add_left (cross j i ne.symm) _).trans (diag i))
  have bound := unit_ball_packing L pos hl sep
  have ratio : 1 / r = 4 * K / η := by unfold r; rw [one_div, inv_div]
  rw [ratio, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E)).finrank_eq,
    Module.finrank_linearMap, ← sq] at bound
  exact bound

end
end QuantumSpaceGap
