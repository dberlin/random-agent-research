module

public import Mathlib

/-! Weighted overlap of translated replacement cells, before or after trimming. -/

public section

namespace PachSelection

open Finset MeasureTheory
open scoped Classical

variable {ι σ X : Type*} {rows : Finset ι} {sign : ι → σ} {u p : ι → ℝ}
  {E : ι → Set X} {α : ℝ}

/-- `E y` is the set of centers at which row `y` passes the cell test. Only
this last, inclusive height cutoff depends on the sampled row within a sign. -/
@[expose] noncomputable def cutoffRows (rows : Finset ι) (sign : ι → σ) (u : ι → ℝ)
    (E : ι → Set X) (x : ι) (v : X) : Finset ι :=
  rows.filter fun y => sign y = sign x ∧ u y ≤ u x ∧ v ∈ E y

/-- Lightness uses original index weights and requires the own shift to pass. -/
@[expose] def cutoffLight (rows : Finset ι) (sign : ι → σ) (u : ι → ℝ)
    (E : ι → Set X) (p : ι → ℝ) (α : ℝ) (x : ι) : Set X :=
  {v | v ∈ E x ∧ (∑ y ∈ cutoffRows rows sign u E x v, p y) < α}

theorem cutoffRows_mono {x y : ι} (hs : sign y = sign x) (hu : u y ≤ u x) (v : X) :
    cutoffRows rows sign u E y v ⊆ cutoffRows rows sign u E x v := by
  intro z hz
  obtain ⟨hr, h, hle, he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hr, h.trans hs, hle.trans hu, he⟩

/-- At any center, a largest cutoff among eligible light indices captures them
all, even if several indices attain that cutoff or their rows coincide. -/
theorem cutoffLight_overlap_lt (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (s : σ) (v : X) :
    (∑ x ∈ rows with sign x = s ∧ v ∈ cutoffLight rows sign u E p α x, p x) < α := by
  let S := rows.filter fun x => sign x = s ∧ v ∈ cutoffLight rows sign u E p α x
  change (∑ x ∈ S, p x) < α
  obtain h | h := S.eq_empty_or_nonempty
  · simpa [h] using hα
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image u h
  obtain ⟨_, hs, hl⟩ := mem_filter.mp hx
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ ?_) hl.2
  · intro y hy
    obtain ⟨hr, hys, hyl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hr, hys.trans hs.symm, hmax y hy, hyl.1⟩
  · exact fun y hy _ => hp y (mem_filter.mp hy).1

/-- The two projective charts may overlap when the center omits the sign. -/
theorem cutoffLight_two_signs_lt {sgn : ι → Bool} (hp : ∀ x ∈ rows, 0 ≤ p x)
    (hα : 0 < α) (v : X) :
    (∑ x ∈ rows with v ∈ cutoffLight rows sgn u E p α x, p x) < 2 * α := by
  have h := cutoffLight_overlap_lt (sign := sgn) (u := u) (E := E) hp hα
  rw [two_mul]
  refine lt_of_eq_of_lt ?_ (add_lt_add (h true v) (h false v))
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases hs : sgn x <;> simp

/-- For a direction on the sphere the center itself determines the sign, so
pretrim counting pays for only one chart at each direction. -/
theorem cutoffLight_direction_lt (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α)
    (v : X) (s : σ) (hs : ∀ x ∈ rows, v ∈ E x → sign x = s) :
    (∑ x ∈ rows with v ∈ cutoffLight rows sign u E p α x, p x) < α := by
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (cutoffLight_overlap_lt (sign := sign) (u := u) (E := E) hp hα s v)
  · intro x hx
    obtain ⟨hr, hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr, hs x hr hl.1, hl⟩
  · exact fun x hx _ => hp x (mem_filter.mp hx).1

section Integration

variable [MeasurableSpace X] {μ : Measure X} {ρ : ι → X → ℝ} {g : X → ℝ}

theorem measurableSet_cutoffLight (hE : ∀ y ∈ rows, MeasurableSet (E y)) {x : ι}
    (hx : x ∈ rows) : MeasurableSet (cutoffLight rows sign u E p α x) := by
  have hm : Measurable (fun v => ∑ y ∈ cutoffRows rows sign u E x v, p y) := by
    simp only [cutoffRows, sum_filter]
    refine Finset.measurable_fun_sum _ fun y hy => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases h : sign y = sign x ∧ u y ≤ u x
    · simp only [h, true_and]
      exact hE y hy
    · simp only [← and_assoc, h, false_and, Set.ofPred_false, MeasurableSet.empty]
  exact (hE x hx).inter (measurableSet_lt hm (measurable_const (a := α)))

/-- Exchange the finite weighted sum and the integral. The upper envelope is
needed only on the counted events, so the row density can include further
restrictions without changing the retention test. -/
private theorem weighted_event_integral_le {A : ℝ} {L : ι → Set X}
    (hL : ∀ x ∈ rows, MeasurableSet (L x)) (hp : ∀ x ∈ rows, 0 ≤ p x)
    (hρ : ∀ x ∈ rows, Measurable (ρ x)) (hg : Integrable g μ) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ x ∈ rows, ∀ v ∈ L x, ρ x v ∈ Set.Icc 0 (g v))
    (hover : ∀ v, (∑ x ∈ rows with v ∈ L x, p x) ≤ A) :
    (∑ x ∈ rows, p x * ∫ v in L x, ρ x v ∂μ) ≤ A * ∫ v, g v ∂μ := by
  let f (x : ι) := (L x).indicator (ρ x)
  have hf (x : ι) (hx : x ∈ rows) : Integrable (f x) μ := by
    refine hg.mono' ((hρ x hx).indicator (hL x hx)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ L x
    · obtain ⟨hn, hu⟩ := hb x hx v hv
      simpa only [f, Set.indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg hn] using hu
    · simpa [f, hv] using hg0 v
  have hi (x : ι) (hx : x ∈ rows) := (hf x hx).const_mul (p x)
  calc
    _ = ∫ v, ∑ x ∈ rows, p x * f x v ∂μ := by
      rw [integral_finsetSum rows hi]
      refine sum_congr rfl fun x hx => ?_
      rw [integral_const_mul, integral_indicator (hL x hx)]
    _ ≤ ∫ v, A * g v ∂μ := by
      refine integral_mono (integrable_finsetSum rows hi) (hg.const_mul A) fun v => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hover v) (hg0 v))
      rw [sum_mul, sum_filter]
      refine sum_le_sum fun x hx => ?_
      by_cases hv : v ∈ L x
      · simpa only [f, Set.indicator_of_mem hv, hv, ↓reduceIte] using
          mul_le_mul_of_nonneg_left (hb x hx v hv).2 (hp x hx)
      · simp [f, hv]
    _ = _ := integral_const_mul _ _

/-- Two-sign weighted overlap for arbitrary center measures and a common
integrable density envelope. No normalization or absence of atoms is needed. -/
theorem cutoffLight_two_signs_integral_le {sgn : ι → Bool}
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hE : ∀ x ∈ rows, MeasurableSet (E x))
    (hρ : ∀ x ∈ rows, Measurable (ρ x)) (hg : Integrable g μ) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ x ∈ rows, ∀ v ∈ cutoffLight rows sgn u E p α x, ρ x v ∈ Set.Icc 0 (g v)) :
    (∑ x ∈ rows, p x * ∫ v in cutoffLight rows sgn u E p α x, ρ x v ∂μ) ≤
      2 * α * ∫ v, g v ∂μ :=
  weighted_event_integral_le (fun _ hx => measurableSet_cutoffLight hE hx) hp hρ hg hg0 hb
    (fun v => (cutoffLight_two_signs_lt hp hα v).le)

/-- In particular, with the projective weight already in the finite measure,
a uniform real bound on the remaining row density suffices. -/
theorem cutoffLight_two_signs_density_le {sgn : ι → Bool} [IsFiniteMeasure μ] {C : ℝ}
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hE : ∀ x ∈ rows, MeasurableSet (E x))
    (hρ : ∀ x ∈ rows, Measurable (ρ x)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ rows, ∀ v ∈ cutoffLight rows sgn u E p α x, ρ x v ∈ Set.Icc 0 C) :
    (∑ x ∈ rows, p x * ∫ v in cutoffLight rows sgn u E p α x, ρ x v ∂μ) ≤
      2 * α * C * μ.real Set.univ := by
  have h := cutoffLight_two_signs_integral_le hp hα hE hρ (integrable_const (μ := μ) C)
    (fun _ => hC) hb
  rwa [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ), ← mul_assoc] at h

/-- Pretrim version: use the full eligible cell and count with spherical area.
The density can include row-dependent support conditions and determinant weights. -/
theorem cutoffLight_direction_integral_le (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α)
    (hE : ∀ x ∈ rows, MeasurableSet (E x)) (s : X → σ)
    (hs : ∀ v, ∀ x ∈ rows, v ∈ E x → sign x = s v)
    (hρ : ∀ x ∈ rows, Measurable (ρ x)) (hg : Integrable g μ) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ x ∈ rows, ∀ v ∈ cutoffLight rows sign u E p α x, ρ x v ∈ Set.Icc 0 (g v)) :
    (∑ x ∈ rows, p x * ∫ v in cutoffLight rows sign u E p α x, ρ x v ∂μ) ≤
      α * ∫ v, g v ∂μ :=
  weighted_event_integral_le (fun _ hx => measurableSet_cutoffLight hE hx) hp hρ hg hg0 hb
    (fun v => (cutoffLight_direction_lt hp hα v (s v) (hs v)).le)

end Integration

section Projective

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {sgn : ι → Bool} {w : ι → X} {H : Set X}

/-- The centers for which the inverse translated shift `σ (w - v) / u` belongs
to `H`. Take the trimmed body in Theorem 2′ and the whole body in Theorem 2‴. -/
@[expose] def translatedCell (sgn : ι → Bool) (u : ι → ℝ) (w : ι → X) (H : Set X)
    (x : ι) : Set X := {v | ((if sgn x then 1 else -1 : ℝ) / u x) • (w x - v) ∈ H}

theorem mem_translatedCell_iff {x : ι} (hu : 0 < u x) (z : X) :
    w x - ((if sgn x then 1 else -1 : ℝ) * u x) • z ∈ translatedCell sgn u w H x ↔
      z ∈ H := by
  have h : ((if sgn x then 1 else -1 : ℝ) / u x) *
      ((if sgn x then 1 else -1 : ℝ) * u x) = 1 := by
    split <;> field_simp
  simp only [translatedCell, Set.mem_ofPred_eq, sub_sub_cancel, smul_smul, h, one_smul]

/-- With `u x = ‖n + B (w x)‖`, a small own shift in the row span controls
the projective height of the center for either sign. -/
theorem translatedCell_height_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →ₗ[ℝ] Y) (n : Y) {x : ι} {η : ℝ} {v : X}
    (hu : 0 < u x) (hw : ‖n + B (w x)‖ = u x)
    (hz : ‖B (((if sgn x then 1 else -1 : ℝ) / u x) • (w x - v))‖ ≤ η) :
    ‖n + B v‖ ≤ (1 + η) * u x := by
  have hs : |(if sgn x then 1 else -1 : ℝ)| = 1 := by split <;> simp
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu, hs, one_div,
    inv_mul_le_iff₀ hu] at hz
  calc
    _ = ‖(n + B (w x)) - B (w x - v)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖n + B (w x)‖ + ‖B (w x - v)‖ := norm_sub_le ..
    _ ≤ _ := by rw [hw]; linarith

variable [MeasurableSpace X] [BorelSpace X]

theorem measurableSet_translatedCell (hH : MeasurableSet H) (x : ι) :
    MeasurableSet (translatedCell sgn u w H x) :=
  hH.preimage (show Continuous (fun v => ((if sgn x then 1 else -1 : ℝ) / u x) •
    (w x - v)) by fun_prop).measurable

/-- Theorem 2′, after the shift-to-center change of variables. `good` is the
extra restriction on the own shift, not part of the mass used to test lightness.
The height comparison turns the determinant factor and Jacobian into a common
projective density of exponent `k + 1`. -/
theorem translatedCell_light_integral_le {μ : Measure X} {k : ℕ} {Δ V η : ℝ}
    {U : X → ℝ} {good : ι → Set X}
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hu : ∀ x ∈ rows, 0 < u x)
    (hH : MeasurableSet H) (hgood : ∀ x ∈ rows, MeasurableSet (good x))
    (hΔ : 0 ≤ Δ) (hV : 0 < V) (hη : 0 ≤ η) (hU : ∀ v, 0 < U v)
    (hi : Integrable (fun v => (U v ^ (k + 1))⁻¹) μ)
    (hcomp : ∀ x ∈ rows, ∀ v ∈ good x, U v ≤ (1 + η) * u x) :
    (∑ x ∈ rows, p x * ∫ v in cutoffLight rows sgn u (translatedCell sgn u w H) p α x,
      (good x).indicator (fun _ => Δ / u x * (V * u x ^ k)⁻¹) v ∂μ) ≤
      2 * α * (Δ * (1 + η) ^ (k + 1) / V) * ∫ v, (U v ^ (k + 1))⁻¹ ∂μ := by
  let C := Δ * (1 + η) ^ (k + 1) / V
  have hC : 0 ≤ C := by unfold C; positivity
  rw [mul_assoc (2 * α), ← integral_const_mul]
  refine cutoffLight_two_signs_integral_le hp hα (fun x _ => measurableSet_translatedCell hH x)
    (fun x hx => measurable_const.indicator (hgood x hx)) (hi.const_mul C)
    (fun v => mul_nonneg hC (by have := hU v; positivity)) ?_
  intro x hx v _
  have hux := hu x hx
  have huv := hU v
  by_cases hv : v ∈ good x
  · rw [Set.indicator_of_mem hv]
    refine ⟨by positivity, ?_⟩
    have hpow := pow_le_pow_left₀ huv.le (hcomp x hx v hv) (k + 1)
    rw [mul_pow] at hpow
    change Δ / u x * (V * u x ^ k)⁻¹ ≤ C * (U v ^ (k + 1))⁻¹
    unfold C
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hΔ hV.le)
  · rw [Set.indicator_of_notMem hv]
    exact ⟨le_rfl, mul_nonneg hC (by positivity)⟩

end Projective

end PachSelection
