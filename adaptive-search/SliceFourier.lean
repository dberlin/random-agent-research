module

public import Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! # Fourier bounds for sums of independent Bernoulli bits

The largest atom and the largest difference of adjacent masses of a sum of independent
Bernoulli variables of variance `U`, by Fourier inversion on `[-π, π]`. -/

namespace AdaptiveSearch

open Finset MeasureTheory

namespace Fourier

open Complex (I)

variable {ι : Type*} [DecidableEq ι]

/-- Weight of the subset `t` of ones. -/
noncomputable def wgt (p : ι → ℝ) (s t : Finset ι) : ℝ := (∏ j ∈ t, p j) * ∏ j ∈ s \ t, (1 - p j)

lemma pbin_eq (p : ι → ℝ) (s : Finset ι) (c : ℤ) :
    pbin p s c = ∑ t ∈ s.powerset, if (t.card : ℤ) = c then wgt p s t else 0 := rfl

lemma wgt_nonneg {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {t : Finset ι}
    (ht : t ∈ s.powerset) : 0 ≤ wgt p s t := by
  have hts := Finset.mem_powerset.mp ht
  exact mul_nonneg (Finset.prod_nonneg fun j hj => (hp j (hts hj)).1)
    (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hp j (Finset.mem_sdiff.mp hj).1).2)

lemma sum_wgt (p : ι → ℝ) (s : Finset ι) : ∑ t ∈ s.powerset, wgt p s t = 1 := by
  unfold wgt
  rw [← Finset.prod_add]
  simp

lemma pbin_nonneg {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) :
    0 ≤ pbin p s c := by
  rw [pbin_eq]
  refine Finset.sum_nonneg fun t ht => ?_
  split_ifs
  · exact wgt_nonneg hp ht
  · exact le_rfl

lemma pbin_le_one {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) :
    pbin p s c ≤ 1 := by
  rw [pbin_eq, ← sum_wgt p s]
  refine Finset.sum_le_sum fun t ht => ?_
  split_ifs
  · exact le_rfl
  · exact wgt_nonneg hp ht

/-- Characteristic function. -/
noncomputable def phi (p : ι → ℝ) (s : Finset ι) (t : ℝ) : ℂ :=
  ∏ j ∈ s, ((p j : ℂ) * Complex.exp (I * t) + (1 - (p j : ℂ)))

lemma phi_expand (p : ι → ℝ) (s : Finset ι) (t : ℝ) :
    phi p s t = ∑ T ∈ s.powerset, (wgt p s T : ℂ) * Complex.exp ((T.card : ℂ) * (I * t)) := by
  unfold phi wgt
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_nat_mul]
  push_cast
  ring

omit [DecidableEq ι] in
lemma continuous_phi (p : ι → ℝ) (s : Finset ι) : Continuous (phi p s) := by
  unfold phi
  fun_prop

/-- Orthogonality of characters on `[-π, π]`. -/
lemma integral_char (n : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * I * t) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
    ring
  · have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((n : ℂ) * I * (Real.pi : ℝ)) =
        Complex.exp ((n : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

/-- Fourier inversion. -/
lemma inversion (p : ι → ℝ) (s : Finset ι) (c : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, phi p s t * Complex.exp (-(c : ℂ) * (I * t)) =
      2 * Real.pi * (pbin p s c : ℂ) := by
  have h1 : ∀ t : ℝ, phi p s t * Complex.exp (-(c : ℂ) * (I * t)) =
      ∑ T ∈ s.powerset, (wgt p s T : ℂ) *
        Complex.exp ((((T.card : ℤ) - c : ℤ) : ℂ) * I * t) := by
    intro t
    rw [phi_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_char, pbin_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : (T.card : ℤ) = c
    · simp [h]
      ring
    · have h' : (T.card : ℤ) - c ≠ 0 := sub_ne_zero.mpr h
      simp [h, h']
  · intro T _
    apply Continuous.intervalIntegrable
    fun_prop

lemma norm_single_le (q t : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (ht : |t| ≤ Real.pi) :
    ‖(q : ℂ) * Complex.exp (I * t) + (1 - (q : ℂ))‖ ≤
      Real.exp (-(2 * (q * (1 - q)) / Real.pi ^ 2) * t ^ 2) := by
  have hsq : ‖(q : ℂ) * Complex.exp (I * t) + (1 - (q : ℂ))‖ ^ 2 =
      1 - 2 * (q * (1 - q)) * (1 - Real.cos t) := by
    rw [Complex.sq_norm, mul_comm I, Complex.exp_mul_I, Complex.normSq_apply,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    simp
    linear_combination q ^ 2 * Real.sin_sq_add_cos_sq t
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have hq0 : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hle : ‖(q : ℂ) * Complex.exp (I * t) + (1 - (q : ℂ))‖ ^ 2 ≤
      Real.exp (-(2 * (q * (1 - q)) / Real.pi ^ 2) * t ^ 2) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h2 : 1 - 2 * (q * (1 - q)) * (1 - Real.cos t) ≤
        ((2 : ℕ) : ℝ) * (-(2 * (q * (1 - q)) / Real.pi ^ 2) * t ^ 2) + 1 := by
      have : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by linarith
      have := mul_le_mul_of_nonneg_left this hq0
      have e : ((2 : ℕ) : ℝ) * (-(2 * (q * (1 - q)) / Real.pi ^ 2) * t ^ 2) =
          -(2 * (q * (1 - q) * (2 / Real.pi ^ 2 * t ^ 2))) := by
        push_cast
        ring
      rw [e]
      linarith
    exact h2.trans (Real.add_one_le_exp _)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hle

omit [DecidableEq ι] in
lemma norm_phi_le {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {t : ℝ}
    (ht : |t| ≤ Real.pi) :
    ‖phi p s t‖ ≤ Real.exp (-(2 * (∑ j ∈ s, p j * (1 - p j)) / Real.pi ^ 2) * t ^ 2) := by
  unfold phi
  rw [norm_prod]
  calc ∏ j ∈ s, ‖(p j : ℂ) * Complex.exp (I * t) + (1 - (p j : ℂ))‖
      ≤ ∏ j ∈ s, Real.exp (-(2 * (p j * (1 - p j)) / Real.pi ^ 2) * t ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => norm_single_le _ _ (hp j hj) ht
    _ = Real.exp (-(2 * (∑ j ∈ s, p j * (1 - p j)) / Real.pi ^ 2) * t ^ 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]

lemma gauss_le {b : ℝ} (hb : 0 < b) :
    ∫ t in (-Real.pi)..Real.pi, Real.exp (-b * t ^ 2) ≤ Real.sqrt (Real.pi / b) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

lemma integral_mul_gauss {b : ℝ} (hb : 0 < b) (a c : ℝ) :
    ∫ t in a..c, t * Real.exp (-b * t ^ 2) =
      (Real.exp (-b * a ^ 2) - Real.exp (-b * c ^ 2)) / (2 * b) := by
  have hd : ∀ t ∈ Set.uIcc a c,
      HasDerivAt (fun t : ℝ => -Real.exp (-b * t ^ 2) / (2 * b)) (t * Real.exp (-b * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-b)
    convert (h1.exp.neg.div_const (2 * b)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma abs_gauss_le {b : ℝ} (hb : 0 < b) :
    ∫ t in (-Real.pi)..Real.pi, |t| * Real.exp (-b * t ^ 2) ≤ 1 / b := by
  have hpi := Real.pi_pos
  have hint : ∀ a c : ℝ, IntervalIntegrable (fun t : ℝ => |t| * Real.exp (-b * t ^ 2))
      volume a c := fun a c => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi)]
  have h1 : ∫ t in (-Real.pi)..0, |t| * Real.exp (-b * t ^ 2) =
      -∫ t in (-Real.pi)..0, t * Real.exp (-b * t ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [abs_of_nonpos ht.2, neg_mul]
  have h2 : ∫ t in (0 : ℝ)..Real.pi, |t| * Real.exp (-b * t ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, t * Real.exp (-b * t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpi.le] at ht
    simp only [abs_of_nonneg ht.1]
  rw [h1, h2, integral_mul_gauss hb, integral_mul_gauss hb]
  have he : 0 < Real.exp (-b * Real.pi ^ 2) := Real.exp_pos _
  have : -((Real.exp (-b * (-Real.pi) ^ 2) - Real.exp (-b * 0 ^ 2)) / (2 * b)) +
      (Real.exp (-b * 0 ^ 2) - Real.exp (-b * Real.pi ^ 2)) / (2 * b) =
      (1 - Real.exp (-b * Real.pi ^ 2)) / b := by
    simp only [neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero]
    field_simp
    ring
  rw [this]
  gcongr
  linarith

lemma two_pi_atom_le {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {b : ℝ}
    (hb : b = 2 * (∑ j ∈ s, p j * (1 - p j)) / Real.pi ^ 2) (c : ℤ) :
    2 * Real.pi * pbin p s c ≤ ∫ t in (-Real.pi)..Real.pi, Real.exp (-b * t ^ 2) := by
  have hpi := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => phi p s t * Complex.exp (-(c : ℂ) * (I * t)))
    (g := fun t : ℝ => Real.exp (-b * t ^ 2)) (a := -Real.pi) (b := Real.pi) (by linarith)
    (Filter.Eventually.of_forall fun t ht => by
      have ht' : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have he : ‖Complex.exp (-(c : ℂ) * (I * t))‖ = 1 := by
        have : -(c : ℂ) * (I * t) = ((-(c : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he, mul_one, hb]
      exact norm_phi_le hp ht')
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [inversion, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real] at h
  simp only [Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos hpi] at h
  calc 2 * Real.pi * pbin p s c ≤ 2 * Real.pi * |pbin p s c| := by
        gcongr
        exact le_abs_self _
    _ ≤ _ := h

lemma two_pi_adjacent_le {p : ι → ℝ} {s : Finset ι} (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {b : ℝ}
    (hb : b = 2 * (∑ j ∈ s, p j * (1 - p j)) / Real.pi ^ 2) (c : ℤ) :
    2 * Real.pi * |pbin p s (c + 1) - pbin p s c| ≤
      ∫ t in (-Real.pi)..Real.pi, |t| * Real.exp (-b * t ^ 2) := by
  have hpi := Real.pi_pos
  have hcont : ∀ k : ℤ, Continuous fun t : ℝ => phi p s t * Complex.exp (-(k : ℂ) * (I * t)) := by
    intro k
    have := continuous_phi p s
    fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => phi p s t * Complex.exp (-((c + 1 : ℤ) : ℂ) * (I * t)) -
      phi p s t * Complex.exp (-(c : ℂ) * (I * t)))
    (g := fun t : ℝ => |t| * Real.exp (-b * t ^ 2)) (a := -Real.pi) (b := Real.pi) (by linarith)
    (Filter.Eventually.of_forall fun t ht => by
      have ht' : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have he : ‖Complex.exp (-(c : ℂ) * (I * t))‖ = 1 := by
        have : -(c : ℂ) * (I * t) = ((-(c : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hfac : phi p s t * Complex.exp (-((c + 1 : ℤ) : ℂ) * (I * t)) -
          phi p s t * Complex.exp (-(c : ℂ) * (I * t)) =
          phi p s t * Complex.exp (-(c : ℂ) * (I * t)) *
            (Complex.exp (I * ((-t : ℝ) : ℂ)) - 1) := by
        have : -((c + 1 : ℤ) : ℂ) * (I * t) = -(c : ℂ) * (I * t) + I * ((-t : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.exp_add]
        ring
      have hd : ‖Complex.exp (I * ((-t : ℝ) : ℂ)) - 1‖ ≤ |t| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t)
        simpa using this
      rw [hfac, norm_mul, norm_mul, he, mul_one, mul_comm]
      have h1 := norm_phi_le hp ht'
      rw [← hb] at h1
      exact mul_le_mul hd h1 (norm_nonneg _) (abs_nonneg _))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
    ((hcont _).intervalIntegrable _ _), inversion, inversion, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real] at h
  simpa only [Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos hpi] using h

end Fourier

open Fourier

variable {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)

/-- Largest atom of a sum of independent Bernoulli bits of variance `U`. -/
theorem pbin_atom_le (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (hU : 0 < ∑ j ∈ s, p j * (1 - p j)) (c : ℤ) :
    pbin p s c ≤ Real.sqrt (Real.pi / (8 * ∑ j ∈ s, p j * (1 - p j))) := by
  have hpi := Real.pi_pos
  set U := ∑ j ∈ s, p j * (1 - p j) with hUdef
  have hb : 0 < 2 * U / Real.pi ^ 2 := by positivity
  have h := (two_pi_atom_le hp rfl c).trans (gauss_le hb)
  have e : Real.pi / (2 * U / Real.pi ^ 2) = (2 * Real.pi) ^ 2 * (Real.pi / (8 * U)) := by
    field_simp
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- Largest difference of adjacent masses. -/
theorem pbin_adjacent_le (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (hU : 0 < ∑ j ∈ s, p j * (1 - p j))
    (c : ℤ) :
    |pbin p s (c + 1) - pbin p s c| ≤ Real.pi / (4 * ∑ j ∈ s, p j * (1 - p j)) := by
  have hpi := Real.pi_pos
  set U := ∑ j ∈ s, p j * (1 - p j) with hUdef
  have hb : 0 < 2 * U / Real.pi ^ 2 := by positivity
  have h := (two_pi_adjacent_le hp rfl c).trans (abs_gauss_le hb)
  have e : 1 / (2 * U / Real.pi ^ 2) = (2 * Real.pi) * (Real.pi / (4 * U)) := by
    field_simp
    ring
  rw [e] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem pbin_atom_le_one (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) : pbin p s c ≤ 1 :=
  Fourier.pbin_le_one hp c

theorem pbin_adjacent_le_one (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) :
    |pbin p s (c + 1) - pbin p s c| ≤ 1 := by
  have h1 := Fourier.pbin_nonneg hp c
  have h2 := Fourier.pbin_nonneg hp (c + 1)
  have h3 := Fourier.pbin_le_one hp c
  have h4 := Fourier.pbin_le_one hp (c + 1)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end AdaptiveSearch
