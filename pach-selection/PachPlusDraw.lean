module

public import PachPlusPerm
public import PachFloor
public import PachGramVolume

/-! # The simultaneous good draw in Theorem 2′

Use the product of the uniform laws on the full cells. When testing one color,
resample only its shift, with the remaining shifts frozen. The trim depends on
the frozen shifts alone, so the same set is used for every replacement and every
frame in the fiber payment. The determinant tilt is left unnormalized. -/

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Matrix WithLp Real MeasureTheory PlusCell PlusPerm
open scoped Classical

/-- The advertised proportion, writing `d^(5/2)` as `d² √d`. -/
def alphaPlus (k : ℕ) : ℝ :=
  let d := (k : ℝ) + 1
  √(determinantFloor (k+1)) * scale k ^ k /
    (4 * exp 1 * d^2 * √d * k.factorial * ballKappa (k+1) * (1 + eta k)^(k+1))

namespace PlusDraw

variable {k : ℕ} {i : Fin (k+1)}

/-- The common untrimmed volume, evaluated in color zero. -/
def cellVolume (k : ℕ) := volume.real (cell (0 : Fin (k+1)) (scale k) (cutoff k))

/-- Threshold before using the volume lower bound. -/
def alpha (k : ℕ) : ℝ :=
  let d := (k : ℝ) + 1
  √(determinantFloor (k+1)) * cellVolume k /
    (2 * d^2 * √d * ballKappa (k+1) * (1 + eta k)^(k+1))

theorem volume_eq_cellVolume (i : Fin (k+1)) :
    volume.real (cell i (scale k) (cutoff k)) = cellVolume k :=
  congrArg ENNReal.toReal (volume_eq i 0 _ _)

theorem cellVolume_pos (hk : 0 < k) : 0 < cellVolume k := by
  have hb := (parameters hk).2.2
  exact lt_of_lt_of_le (by positivity) (volume_lower hk (0 : Fin (k+1)) hb.le)

theorem eta_nonneg (hk : 0 < k) : 0 ≤ eta k := by
  have hb := (parameters hk).2.2
  have hL := zero_lt_one.trans_le (parameters hk).1
  unfold eta; positivity

theorem alphaPlus_pos (hk : 0 < k) : 0 < alphaPlus k := by
  have hb := (parameters hk).2.2
  have hη := eta_nonneg hk
  have hG := determinantFloor_pos (Nat.succ_pos k)
  have hκ := ballKappa_pos (Nat.succ_pos k)
  unfold alphaPlus; dsimp; positivity

theorem alphaPlus_le (hk : 0 < k) : alphaPlus k ≤ alpha k := by
  have hb := (parameters hk).2.2
  have hη := eta_nonneg hk
  have hκ := ballKappa_pos (Nat.succ_pos k)
  have hv : scale k ^ k / (2 * exp 1 * k.factorial) ≤ cellVolume k :=
    volume_lower hk (0 : Fin (k+1)) hb.le
  unfold alpha alphaPlus
  dsimp
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)) (by positivity))
  field_simp
  ring

private theorem ball_eq (i : Fin (k+1)) :
    volume.real (Metric.closedBall (0 : WithLp 2 (ShiftSpace i × ℝ)) 1) = ballKappa (k+1) := by
  rw [volume_real_closedBall_eq_kappa _ zero_le_one, one_pow, mul_one,
    (WithLp.linearEquiv 2 ℝ (ShiftSpace i × ℝ)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace, card_others]

/-- One light-event payment costs at most `Z/(2d)` under the unnormalized tilt. -/
theorem payment_budget (hk : 0 < k) {Z : ℝ} (hZ : determinantFloor (k+1) ≤ Z) :
    let d := (k : ℝ) + 1
    √(Z*d) * (alpha k * (1 + eta k)^(k+1) * d * ballKappa (k+1) / cellVolume k) ≤ Z / (2*d) := by
  let d := (k : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hz := (determinantFloor_pos (Nat.succ_pos k)).trans_le hZ
  have hκ := ballKappa_pos (Nat.succ_pos k)
  have hv := cellVolume_pos hk
  have hη := eta_nonneg hk
  have hs : 0 < √d := by positivity
  change √(Z*d) * (√(determinantFloor (k+1)) * cellVolume k /
    (2 * d^2 * √d * ballKappa (k+1) * (1 + eta k)^(k+1)) * (1 + eta k)^(k+1) * d *
      ballKappa (k+1) / cellVolume k) ≤ Z / (2*d)
  rw [Real.sqrt_mul hz.le]
  have h : √Z * √(determinantFloor (k+1)) ≤ Z :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hZ) (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hz.le)
  field_simp
  exact h

def discard (k : ℕ) := 2 * (((k : ℝ) + 1)^7)⁻¹ + (((k : ℝ) + 1)^8)⁻¹

/-- The small-dimensional endpoint is included: `d ≥ 2`. -/
theorem discard_budget (hk : 0 < k) : ((k : ℝ) + 1) * discard k < 1 / 3 := by
  let d := (k : ℝ) + 1
  have hd : 2 ≤ d := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold d; linarith
  have hd0 : 0 < d := by linarith
  have h6 := pow_le_pow_left₀ (by norm_num) hd 6
  have h7 := pow_le_pow_left₀ (by norm_num) hd 7
  change d * (2 * (d^7)⁻¹ + (d^8)⁻¹) < 1/3
  rw [show d * (2 * (d^7)⁻¹ + (d^8)⁻¹) = 2 / d^6 + 1 / d^7 by field_simp]
  refine lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h7)) (by norm_num)

/-- Chart coordinates give the same norm as the zero-padded row combination. -/
theorem chart_norm {κ : Fin (k+1) → Type*} (X : ∀ i, κ i → Fin (k+1) → ℝ)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun l => X l (J l)).det ≠ 0)
    (J : ∀ i, κ i) (i : Fin (k+1)) (z : ShiftSpace i) :
    ‖(frameChart X i J hd).B z‖ = ‖lightRows (Matrix.of fun l => X l (J l)) i z‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.optionSubtypeNe i).symm
  refine ((chartCoordinates X i J hd).norm_B z).trans ?_
  rw [lightRows_apply, ← e.norm_map, map_sum]
  congr 1

end PlusDraw

/-- The original-index list at the translated center; the norm test concerns
only the sampled shift, never the candidates in this list. -/
def FiberChart.plusRows {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : FiberChart A E) (H : Set E) (x : A) (z : E) : Finset A :=
  cutoffRows univ C.sgn C.height (translatedCell C.sgn C.height C.w H) x
    (shiftToCenter (C.sgn x) (C.height x) (C.w x) z)

namespace PlusDraw
variable {k : ℕ} {i : Fin (k+1)} {A : Type*} [Fintype A]

/-- `H_i` has a closed graph even when the candidate shift also varies. -/
private theorem trim_measurable {w : LightShifts (k+1) → ShiftSpace i} (hw : Continuous w) :
    MeasurableSet {s | w s ∈ trim i (scale k) (cutoff k) (trimLevel k) s} := by
  exact ((compact i _ _).measurableSet.preimage hw.measurable).inter
    (lightTrim_closed ((lightPad i).continuous_of_finiteDimensional.comp hw) continuous_id).measurableSet

/-- Failure includes discarded draws; only its surviving part is charged as light. -/
def failure (C : FiberChart A (ShiftSpace i)) (x : A) (p : A → ℝ) : Set (LightShifts (k+1)) :=
  {s | s i ∉ trim i (scale k) (cutoff k) (trimLevel k) s ∨ eta k < ‖C.B (s i)‖ ∨
    (∑ y ∈ C.plusRows (trim i (scale k) (cutoff k) (trimLevel k) s) x (s i), p y) < alpha k}

theorem measurable_failure (C : FiberChart A (ShiftSpace i)) (x : A) (p : A → ℝ) :
    MeasurableSet (failure C x p) := by
  have hi : Continuous (fun s : LightShifts (k+1) => s i) := continuous_apply i
  have hn := (C.B.continuous_of_finiteDimensional.comp hi).norm.measurable
  refine (trim_measurable hi).compl.union
    ((measurableSet_lt (measurable_const (a := eta k)) hn).union
      (measurableSet_lt (f := fun s : LightShifts (k+1) =>
        ∑ y ∈ C.plusRows (trim i (scale k) (cutoff k) (trimLevel k) s) x (s i), p y)
        ?_ (measurable_const (a := alpha k))))
  simp only [FiberChart.plusRows, cutoffRows, sum_filter]
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  have hy : MeasurableSet {s : LightShifts (k+1) |
      C.sgn y = C.sgn x ∧ C.height y ≤ C.height x ∧
      shiftToCenter (C.sgn x) (C.height x) (C.w x) (s i) ∈
        translatedCell C.sgn C.height C.w (trim i (scale k) (cutoff k) (trimLevel k) s) y} := by
    by_cases h : C.sgn y = C.sgn x ∧ C.height y ≤ C.height x
    · simp only [h, true_and, translatedCell, Set.mem_ofPred_eq]
      apply trim_measurable
      unfold shiftToCenter
      fun_prop
    · simp only [← and_assoc, h, false_and, Set.ofPred_false, MeasurableSet.empty]
  convert (measurable_const (a := p y)).indicator hy using 1
  funext s
  split_ifs with h
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]

/-- A section in the own coordinate has a fixed trim for all possible replacements. -/
theorem failure_section (C : FiberChart A (ShiftSpace i)) (x : A) (p : A → ℝ)
    (s : LightShifts (k+1)) :
    let H := trim i (scale k) (cutoff k) (trimLevel k) s
    {w | Function.update s i w ∈ failure C x p} ⊆
      {w | w ∉ H} ∪ {w | eta k < ‖C.B w‖} ∪
      shiftLightEvent univ C.sgn C.height C.w H (fun _ => {w | ‖C.B w‖ ≤ eta k}) p (alpha k) x := by
  intro H w hw
  simp only [failure, Set.mem_ofPred_eq, Function.update_self, trim_update] at hw
  by_cases h : w ∈ H
  · by_cases hn : eta k < ‖C.B w‖
    · exact Or.inl (Or.inr hn)
    · exact Or.inr ⟨h, le_of_not_gt hn, (hw.resolve_left (not_not.mpr h)).resolve_left hn⟩
  · exact Or.inl (Or.inl h)

/-- Product of the full (not trimmed) uniform cell laws. -/
def law (i : Fin (k+1)) : Measure (ShiftSpace i) :=
  ProbabilityTheory.cond volume (cell i (scale k) (cutoff k))

private theorem law_prob (hk : 0 < k) (i : Fin (k+1)) : IsProbabilityMeasure (law i) :=
  (theorem2_prime_cell hk i).2.2.2.2

private theorem supported (hk : 0 < k) :
    ∀ᵐ s ∂Measure.pi (law (k := k)), ∀ i, s i ∈ cell i (scale k) (cutoff k) := by
  let : ∀ i : Fin (k+1), IsProbabilityMeasure (law i) := law_prob hk
  refine ae_all_iff.mpr fun i => (measurePreserving_eval law i).quasiMeasurePreserving.ae ?_
  exact ProbabilityTheory.ae_cond_mem (compact i _ _).measurableSet

/-- Refresh the `i`-th coordinate with an independent uniform own shift. -/
private theorem refresh (hk : 0 < k) (i : Fin (k+1)) :
    MeasurePreserving (fun r : LightShifts (k+1) × ShiftSpace i => Function.update r.1 i r.2)
      ((Measure.pi law).prod (law i)) (Measure.pi law) := by
  let : ∀ j : Fin (k+1), IsProbabilityMeasure (law j) := law_prob hk
  have hm : Measurable (fun r : LightShifts (k+1) × ShiftSpace i => Function.update r.1 i r.2) :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  let R := Function.update S i Set.univ
  have he : (fun r : LightShifts (k+1) × ShiftSpace i => Function.update r.1 i r.2) ⁻¹'
      Set.univ.pi S = Set.univ.pi R ×ˢ S i := by
    ext ⟨s,w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst j; simp [R]
      · simpa [R, Function.update_of_ne hj] using h j
    · rintro ⟨h,g⟩ j
      by_cases hj : j = i
      · subst j; simpa
      · simpa [R, Function.update_of_ne hj] using h j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS), he, Measure.prod_prod, Measure.pi_pi,
    mul_comm, Fintype.prod_eq_mul_prod_subtype_ne (fun j => law j (R j)) i,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => law j (S j)) i]
  simp only [R, Function.update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun j _ => by rw [Function.update_of_ne j.property]

private def slice (i : Fin (k+1)) (F : Set (LightShifts (k+1))) (s : LightShifts (k+1)) :=
  (law i).real {w | Function.update s i w ∈ F}

/-- Fubini for the section probability, including its integrability. -/
private theorem slice_integral (hk : 0 < k) (i : Fin (k+1)) {F : Set (LightShifts (k+1))}
    (hm : MeasurableSet F) :
    Integrable (slice i F) (Measure.pi law) ∧
    (Measure.pi law).real F = ∫ s, slice i F s ∂Measure.pi law := by
  let : ∀ j : Fin (k+1), IsProbabilityMeasure (law j) := law_prob hk
  let T := fun r : LightShifts (k+1) × ShiftSpace i => Function.update r.1 i r.2
  have ht : MeasurePreserving T ((Measure.pi law).prod (law i)) (Measure.pi law) := refresh hk i
  let f := (T ⁻¹' F).indicator (1 : LightShifts (k+1) × ShiftSpace i → ℝ)
  have hf : Integrable f ((Measure.pi law).prod (law i)) :=
    (integrable_const _).indicator (hm.preimage ht.measurable)
  have he : slice i F = fun s => ∫ w, f (s,w) ∂law i := by
    funext s
    have h : MeasurableSet {w | Function.update s i w ∈ F} :=
      (hm.preimage ht.measurable).preimage (measurable_const.prodMk measurable_id)
    exact (integral_indicator_one h).symm
  rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [← ht.measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one
    (hm.preimage ht.measurable), integral_prod _ hf]

/-- Sum over frames *inside* the integral over the frozen shifts. No independence
of the failure events is needed. -/
private theorem simultaneous {Ω : Type*} [Fintype Ω] (hk : 0 < k)
    (W : Ω → ℝ) (hW : ∀ J, 0 ≤ W J) (hZ : 0 < ∑ J, W J)
    (F : Ω → Fin (k+1) → Set (LightShifts (k+1))) (hm : ∀ J i, MeasurableSet (F J i))
    (hpay : ∀ i (s : LightShifts (k+1)), (∀ l, s l ∈ cell l (scale k) (cutoff k)) →
      (∑ J, W J * slice i (F J i) s) ≤
        (∑ J, W J) * discard k + (∑ J, W J) / (2 * ((k : ℝ) + 1))) :
    ∃ J s, ∀ i, s ∉ F J i := by
  let : ∀ j : Fin (k+1), IsProbabilityMeasure (law j) := law_prob hk
  let ν := Measure.pi (law (k := k))
  let Z := ∑ J, W J
  let d := (k : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hbound (i : Fin (k+1)) :
      (∑ J, W J * ν.real (F J i)) ≤ Z * discard k + Z / (2*d) := by
    have hi (J) (_ : J ∈ univ) : Integrable (fun s => W J * slice i (F J i) s) ν :=
      (slice_integral hk i (hm J i)).1.const_mul _
    have hs : (fun s => ∑ J, W J * slice i (F J i) s) ≤ᵐ[ν]
        fun _ => Z * discard k + Z / (2*d) :=
      (supported hk).mono (fun s h => hpay i s h)
    have h := integral_mono_ae (integrable_finsetSum univ hi) (integrable_const _) hs
    rw [integral_finsetSum univ hi, integral_const, probReal_univ, one_smul] at h
    refine le_trans (le_of_eq (sum_congr rfl fun J _ => ?_)) h
    rw [integral_const_mul, ← (slice_integral hk i (hm J i)).2]
  by_contra! hn
  have hge : Z ≤ ∑ J, ∑ i, W J * ν.real (F J i) := by
    refine sum_le_sum fun J _ => ?_
    have hun : (⋃ i, F J i) = Set.univ :=
      Set.eq_univ_of_forall fun s => Set.mem_iUnion.mpr (hn J s)
    have hu := measureReal_iUnion_fintype_le (μ := ν) (F J)
    rw [hun, probReal_univ] at hu
    rw [← mul_sum]
    exact le_mul_of_one_le_right (hW J) hu
  have hi := sum_le_sum (s := univ) (fun i _ => hbound i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one, sum_comm] at hi
  have he : d * (Z * discard k + Z / (2*d)) = Z * (d * discard k + 1/2) := by
    field_simp
  have hb : d * discard k + 1/2 < 1 := by
    have : d * discard k < 1/3 := discard_budget hk
    linarith
  exact (mul_lt_of_lt_one_right (show 0 < Z from hZ) hb).not_ge ((hge.trans hi).trans_eq he)

/-- Payment for the two discarded events at a fixed frame and fixed other shifts.
Everything else is the light event of the existing projective fiber theorem. -/
private theorem slice_bound {κ : Fin (k+1) → Type*} [∀ l, Fintype (κ l)]
    (hk : 0 < k) (X : ∀ l, κ l → Fin (k+1) → ℝ)
    (hd : ∀ J : ∀ l, κ l, (Matrix.of fun l => X l (J l)).det ≠ 0)
    (hu : ∀ l j, X l j ⬝ᵥ X l j = 1)
    (J : ∀ l, κ l) (p : κ i → ℝ) (s : LightShifts (k+1))
    (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k)) :
    let C := frameChart X i J hd
    slice i (failure C (J i) p) s ≤ discard k +
      C.light (cell i (scale k) (cutoff k)) (trim i (scale k) (cutoff k) (trimLevel k) s)
        p (alpha k) (eta k) (J i) := by
  let : IsProbabilityMeasure (law i) := law_prob hk i
  let D := Matrix.of fun l => X l (J l)
  have hD (l) (_ : l ≠ i) : ‖toLp 2 (D l)‖ = 1 := by
    have h : ‖toLp 2 (D l)‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hu l (J l)
    nlinarith [norm_nonneg (toLp 2 (D l))]
  obtain ⟨ha, hb⟩ := theorem2_prime_trimming hk hs hD
  let C := frameChart X i J hd
  have hb' : (law i).real {w | eta k < ‖C.B w‖} ≤ (((k : ℝ)+1)^8)⁻¹ := by
    simp only [C, chart_norm]
    exact hb
  exact (measureReal_mono (μ := law i) (failure_section C (J i) p s)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add ha hb')) _))

end PlusDraw

open PlusDraw

/-- The good draw in the optimized frame closure. There is one fixed tuple
and one simultaneous shift assignment for every color, with the original
weights (not the balanced sampling weights) on each retained list. -/
theorem exists_plus_draw {k : ℕ} (hk : 0 < k) (hg : Gurvits (k+1))
    {κ : Fin (k+1) → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (V : ∀ i, κ i → Fin (k+1) → ℝ) (p : ∀ i, κ i → ℝ)
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hdet : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ X ∈ closure (frameOrbit V),
      ∃ hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => X i (J i)).det ≠ 0,
      (∀ i j, X i j ⬝ᵥ X i j = 1) ∧
      ∃ (J : ∀ i, κ i) (s : LightShifts (k+1)), ∀ i,
        let H := trim i (scale k) (cutoff k) (trimLevel k) s
        let C := frameChart X i J hd
        s i ∈ H ∧ ‖lightRows (Matrix.of fun l => X l (J l)) i (s i)‖ ≤ eta k ∧
        alphaPlus k ≤ ∑ y ∈ C.plusRows H (J i) (s i), p i y := by
  obtain ⟨X, hx, q, hq, hd, hu, hpos, hw, hiso, _, hlight⟩ :=
    exists_balanced_frame_light V p hV hdet hp hs
  let W := frameWeight q X
  let Z := ∑ J, W J
  have hz : determinantFloor (k+1) ≤ Z := frameWeight_floor (Nat.succ_pos k) hg
    (fun i j => (hpos i j).le) (fun i => (hq i).2) hu hiso
  have hz0 := (determinantFloor_pos (Nat.succ_pos k)).trans_le hz
  let F := fun (J : ∀ i, κ i) i => failure (frameChart X i J hd) (J i) (p i)
  refine ⟨X, hx, hd, hu, ?_⟩
  suffices ∃ J s, ∀ i, s ∉ F J i by
    obtain ⟨J, s, h⟩ := this
    refine ⟨J, s, fun i => ?_⟩
    have hi := h i
    simp only [F, PlusDraw.failure, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hi
    exact ⟨hi.1, (chart_norm X hd J i (s i)).symm.trans_le hi.2.1,
      (alphaPlus_le hk).trans hi.2.2⟩
  refine simultaneous hk W (fun J => (hw J).le) hz0 F (fun _ _ => measurable_failure _ _ _)
    fun i s hs' => ?_
  let K := cell i (scale k) (cutoff k)
  let H := trim i (scale k) (cutoff k) (trimLevel k) s
  let L := fun J : ∀ i, κ i => (frameChart X i J hd).light K H (p i) (alpha k) (eta k) (J i)
  have hv : 0 < volume.real K := (volume_eq_cellVolume i).symm ▸ cellVolume_pos hk
  obtain ⟨hL, ht, hb⟩ := parameters hk
  have hc : 0 ≤ trimLevel k := by unfold trimLevel; positivity
  have hm := (trim_geometry i hb.le hL hc s).1.measurableSet
  have he := hlight i K H (alpha k) (eta k) (compact _ _ _).measurableSet hv hm
    (fun _ h => h.1) ((alphaPlus_pos hk).trans_le (alphaPlus_le hk)) (eta_nonneg hk)
  rw [Fintype.card_fin, Nat.cast_add_one, PlusDraw.ball_eq, show volume.real K = cellVolume k
    from volume_eq_cellVolume i] at he
  refine le_trans (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
    (slice_bound hk X hd hu J (p i) s (fun l _ => hs' l)) (hw J).le) ?_
  change (∑ J, W J * (discard k + L J)) ≤ Z * discard k + Z / (2 * ((k : ℝ) + 1))
  simp only [mul_add _ (discard k), sum_add_distrib, ← sum_mul]
  exact add_le_add le_rfl (he.trans (payment_budget hk hz))

#check exists_plus_draw
#print axioms PlusDraw.alphaPlus_pos
#print axioms PlusDraw.alphaPlus_le
#print axioms PlusDraw.discard_budget
#print axioms PlusDraw.payment_budget
#print axioms PlusDraw.chart_norm
#print axioms PlusDraw.measurable_failure
#print axioms PlusDraw.failure_section
#print axioms exists_plus_draw

end PachSelection
