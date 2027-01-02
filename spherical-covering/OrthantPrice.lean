module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Finset Set

namespace SphericalCovering

noncomputable section

variable {n : ℕ}

def positiveCone (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

def freedCone (i : Fin n) : Set (Fin n → ℝ) := {x | ∀ j, j ≠ i → 0 < x j}

/-- Assign the null coordinate faces to the nonpositive side. -/
def singleCone (n : ℕ) : Set (Fin n → ℝ) := {x | ∃! i, x i ≤ 0}

theorem open_positiveCone : IsOpen (positiveCone n) := by
  simp only [positiveCone, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem open_freedCone (i : Fin n) : IsOpen (freedCone i) := by
  simp only [freedCone, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_apply j)

theorem orthant_multiplicity (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, (freedCone i).indicator f x) =
      n * (positiveCone n).indicator f x + (singleCone n).indicator f x := by
  classical
  by_cases hp : x ∈ positiveCone n
  · have hfree : ∀ i, x ∈ freedCone i := fun _ j _ => hp j
    have hn : x ∉ singleCone n := fun ⟨i, hi, _⟩ => (hp i).not_ge hi
    simp [hfree, hp, hn]
  rw [indicator_of_notMem hp, mul_zero, zero_add]
  have hex : ∃ i, x i ≤ 0 := by
    by_contra! h
    exact hp h
  obtain ⟨i, hi⟩ := hex
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hji =>
    indicator_of_notMem (fun h : x ∈ freedCone j => hi.not_gt (h i (Ne.symm hji))) f)]
  have iff : x ∈ freedCone i ↔ x ∈ singleCone n := by
    constructor
    · exact fun h => ⟨i, hi, fun j hj => by_contra fun hji => hj.not_gt (h j hji)⟩
    · rintro ⟨k, _, hu⟩ j hji
      exact lt_of_not_ge fun hj => hji ((hu j hj).trans (hu i hi).symm)
  simp only [Set.indicator, iff]

theorem measurable_singleCone : MeasurableSet (singleCone n) := by
  have he : singleCone n = (⋃ i : Fin n, freedCone i) \ positiveCone n := by
    ext x
    constructor
    · rintro ⟨i, hi, hu⟩
      exact ⟨mem_iUnion.mpr ⟨i, fun j hji => lt_of_not_ge fun hj => hji (hu j hj)⟩,
        fun hp => hi.not_gt (hp i)⟩
    · rintro ⟨h, hnp⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i, le_of_not_gt fun hpos => hnp (fun j => by
        by_cases hj : j = i
        · rwa [hj]
        · exact hi j hj), fun j hj => by_contra fun hji => hj.not_gt (hi j hji)⟩
  rw [he]
  exact (MeasurableSet.iUnion fun i => (open_freedCone i).measurableSet).diff
    open_positiveCone.measurableSet

theorem integral_freed_sum {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    (∑ i : Fin n, ∫ x in freedCone i, f x) =
      n * (∫ x in positiveCone n, f x) + ∫ x in singleCone n, f x := by
  have h (i : Fin n) := (open_freedCone i).measurableSet
  simp_rw [← integral_indicator (h _)]
  rw [← integral_finsetSum _ (fun i _ => hf.indicator (h i))]
  simp_rw [orthant_multiplicity]
  rw [integral_add ((hf.indicator open_positiveCone.measurableSet).const_mul (n : ℝ))
    (hf.indicator measurable_singleCone), integral_const_mul,
    integral_indicator open_positiveCone.measurableSet, integral_indicator measurable_singleCone]

def density (Q : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) := Real.exp (-Q x / 2)

def price (Q : (Fin n → ℝ) → ℝ) := (n : ℝ) +
  (∫ x in singleCone n, density Q x) / (∫ x in positiveCone n, density Q x)

def regularForm (n : ℕ) (K : ℝ) (x : Fin n → ℝ) :=
  let a := (K-1) / (n-1 : ℝ)
  (1-a) * (∑ i, x i ^ 2) + a * (∑ i, x i)^2

def regularPrice (n : ℕ) (K : ℝ) := price (regularForm n K)

theorem density_integrable {Q : (Fin n → ℝ) → ℝ} (hq : Continuous Q)
    {c : ℝ} (hc : 0 < c) (h : ∀ x, c * (∑ i, x i ^ 2) ≤ Q x) :
    Integrable (density Q) := by
  have base : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-(c / 2) * x i ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun _ : Fin n => fun y : ℝ => Real.exp (-(c/2) * y^2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity : 0 < c/2))
  have hcont : Continuous (density Q) := by unfold density; fun_prop
  refine base.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [density, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← mul_sum]
  exact Real.exp_le_exp.mpr (by linarith only [h x])

theorem density_mass_pos {Q : (Fin n → ℝ) → ℝ} (hi : Integrable (density Q)) :
    0 < ∫ x in positiveCone n, density Q x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := density Q)
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)) hi.integrableOn).mpr
  have hs : Function.support (density Q) = univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hs, Set.univ_inter]
  exact open_positiveCone.measure_pos volume ⟨fun _ => 1, fun _ => zero_lt_one⟩

theorem regular_integrable (hn : 1 < n) {K : ℝ} (hk : 0 < K) (hk' : K < n) :
    Integrable (density (regularForm n K)) := by
  let a := (K-1) / (n-1 : ℝ)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ha : a < 1 := (div_lt_one (by linarith : (0 : ℝ) < n-1)).mpr (by linarith)
  apply density_integrable (c := min (1-a) K) (by unfold regularForm; fun_prop)
    (lt_min (by linarith) hk)
  intro x
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ (1-a) * (∑ i, x i ^ 2) + a * (∑ i, x i)^2
  rcases le_total 0 a with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans
      (le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _)))
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans
  have hsum : (∑ i, x i)^2 ≤ (n : ℝ) * ∑ i, x i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x
  have he : a * (n-1 : ℝ) = K-1 :=
    div_mul_cancel₀ _ (sub_pos.mpr hn').ne'
  linarith only [mul_le_mul_of_nonpos_left hsum h,
    congrArg (fun t => t * ∑ i, x i ^ 2) he]

theorem freed_price {Q : (Fin n → ℝ) → ℝ} (hf : Integrable (density Q)) :
    (∑ i : Fin n, ∫ x in freedCone i, density Q x) /
        (∫ x in positiveCone n, density Q x) = price Q := by
  rw [integral_freed_sum hf, add_div, mul_div_cancel_right₀ _ (density_mass_pos hf).ne']
  rfl

end
end SphericalCovering
