module
public import ProductLawConverse
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw
open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical Real

/-- The exceptional variance condition (lawL), in the original cost units. -/
def LawL {I : ℕ → Type} [∀ n, Fintype (I n)] (w b : ∀ n, I n → ℝ) : Prop :=
  ∀ δ > 0, Tendsto
    (fun n => ∑ i ∈ univ.filter (fun i : I n => δ * coordS (b n) i < normWeight (w n) (b n) i),
      (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2) atTop (𝓝 0)

variable {I : Type} [Fintype I]

/-- Walsh spectral energy, including the actual centering and normalization. -/
def energy (w b : I → ℝ) (J : Finset I) : ℝ :=
  (2 * (∑ i ∈ J, w i) - totalS w b) / totalT w b

def spectralMass (b : I → ℝ) (J : Finset I) := (walshCoeff (sqrtDensity b) J) ^ 2

lemma spectralMass_sum {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) : ∑ J, spectralMass b J = 1 := by
  simp only [spectralMass, sq, ← walsh_parseval]
  simp_rw [← sq, sqrtDensity_sq hb, unifAvg_prodDensity]

lemma normWeight_variance {w b : I → ℝ} (hT : 0 < totalT w b) :
    ∑ i, normWeight w b i ^ 2 * b i ^ 2 = 1 := by
  have hsq : totalT w b ^ 2 = ∑ i, w i ^ 2 * b i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
  simp_rw [normWeight, div_pow, div_mul_eq_mul_div, ← sum_div, ← hsq]
  exact div_self (by positivity)

omit [Fintype I] in
private lemma coordBounds {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (i : I) :
    0 ≤ coordS b i ∧ coordS b i ≤ 1 ∧ coordS b i ^ 2 = 1 - b i ^ 2 := by
  have h := sq_le_sq.mpr (show |b i| ≤ |(1 : ℝ)| by simpa using hb i)
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith), Real.sq_sqrt (by nlinarith)⟩

section Array
variable {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}

/-- No separate maximum-coordinate infinitesimality assumption is necessary. -/
theorem LawL.infinitesimal (h : LawL w b) (hb : ∀ n i, |b n i| ≤ 1) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, normWeight (w n) (b n) i * |b n i| ≤ ε := by
  intro ε hε
  filter_upwards [(h ε hε).eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))] with n hn i
  by_contra! hi
  have hp := lt_trans hε hi
  have hw : 0 < normWeight (w n) (b n) i :=
    pos_of_mul_pos_left hp (abs_nonneg _)
  have hi' := hi.trans_le (mul_le_of_le_one_right hw.le (hb n i))
  have he := (mul_le_of_le_one_right hε.le (coordBounds (hb n) i).2.1).trans_lt hi'
  have hle := single_le_sum (f := fun j => normWeight (w n) (b n) j ^ 2 * b n j ^ 2)
    (fun _ _ => by positivity) ((mem_filter (p := fun j =>
      ε * coordS (b n) j < normWeight (w n) (b n) j)).mpr ⟨mem_univ i, he⟩)
  have hsq := pow_le_pow_left₀ hε.le hi.le 2
  rw [mul_pow, sq_abs] at hsq
  exact (not_lt.mpr (hsq.trans hle)) hn

/-- The center diverges in units of the standard deviation. In particular every
fixed critical budget eventually admits the constant density. -/
theorem LawL.center (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n)) :
    Tendsto (fun n => totalS (w n) (b n) / totalT (w n) (b n)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let δ := 1 / (4 * (|M| + 1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [(h δ hd).eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n hn
  let v := normWeight (w n) (b n)
  let bad := fun i => δ * coordS (b n) i < v i
  let q := fun i => v i ^ 2 * b n i ^ 2
  have hsum : 1 ≤ (∑ i ∈ univ.filter bad, q i) +
      2 * δ * (totalS (w n) (b n) / totalT (w n) (b n)) := by
    have hs : totalS (w n) (b n) / totalT (w n) (b n) =
        ∑ i, v i * (1 - coordS (b n) i) := by
      unfold totalS totalW totalR
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by unfold v normWeight; ring
    rw [← normWeight_variance (hT n), hs, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨hs0, hs1, hs2⟩ := coordBounds (hb n) i
    have hv : 0 ≤ v i := (div_pos (hw n i) (hT n)).le
    change q i ≤ _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg hv (sub_nonneg.mpr hs1)))
    · next hi =>
      have hl := (not_lt.mp hi).trans (mul_le_of_le_one_right hd.le hs1)
      have h2 : b n i ^ 2 ≤ 2 * (1 - coordS (b n) i) := by nlinarith [sq_nonneg (1 - coordS (b n) i)]
      calc q i = v i * (v i * b n i ^ 2) := by unfold q; ring
           _ ≤ v i * (δ * (2 * (1 - coordS (b n) i))) :=
             mul_le_mul_of_nonneg_left (mul_le_mul hl h2 (sq_nonneg _) hd.le) hv
           _ = _ := by ring
  have hm : 2 * δ * M ≤ 1/2 := by
    unfold δ
    field_simp
    linarith [le_abs_self M]
  change (∑ i ∈ univ.filter bad, q i) < 1/2 at hn
  exact le_of_mul_le_mul_left (by linarith) (show 0 < 2 * δ by positivity)

/-- Sum a local Taylor error on the regular part and a second-moment
bound on its complement. -/
private lemma LawL.small (h : LawL w b) (hT : ∀ n, 0 < totalT (w n) (b n))
    (e : ∀ n, A n → ℝ) (he : ∀ n i, 0 ≤ e n i)
    (C : ℝ) (hC : 0 < C)
    (hall : ∀ n i, e n i ≤ C * (normWeight (w n) (b n) i ^ 2 * b n i ^ 2))
    (hgood : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / C → ∀ n i,
      normWeight (w n) (b n) i ≤ δ * coordS (b n) i →
      e n i ≤ C * δ * (normWeight (w n) (b n) i ^ 2 * b n i ^ 2)) :
    Tendsto (fun n => ∑ i, e n i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (1/C) (ε/2/C)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C * δ ≤ ε/2 := by
    rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right _ _)
  filter_upwards [(h δ hd).eventually (gt_mem_nhds (show 0 < ε/2/C by positivity))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun i _ => he n i)]
  let v := normWeight (w n) (b n)
  let q := fun i => v i ^ 2 * b n i ^ 2
  let bad := fun i => δ * coordS (b n) i < v i
  calc ∑ i, e n i ≤ C * (∑ i ∈ univ.filter bad, q i) + C * δ * ∑ i, q i := by
          rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun i _ => ?_
          have hq : 0 ≤ q i := by unfold q; positivity
          split
          · exact (hall n i).trans (le_add_of_nonneg_right (by positivity))
          · next hi =>
            rw [mul_zero, zero_add]
            exact hgood δ hd (min_le_left _ _) n i (not_lt.mp hi)
       _ < ε := by
          have hq : ∑ i, q i = 1 := normWeight_variance (hT n)
          rw [hq]
          have hh : (∑ i ∈ univ.filter bad, q i) * C < ε/2 := (lt_div_iff₀ hC).mp hn
          linarith
end Array

private def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private def twoChar (p q x y : ℝ) : ℂ := p * wave x + q * wave y

private lemma twoChar_norm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (x y : ℝ) : ‖twoChar p q x y‖ ≤ 1 := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, wave_norm, wave_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq, mul_one, mul_one, hs]

private lemma twoChar_error {p q x y V : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hc : p*x + q*y = 0) (hv : p*x^2 + q*y^2 = V) :
    ‖twoChar p q x y - 1‖ ≤ V/2 ∧
    ∀ r : ℝ, r ≤ 1 → |x| ≤ r → |y| ≤ r →
      ‖twoChar p q x y - (1 - (V : ℂ)/2)‖ ≤ r * V := by
  have hm (f : ℝ → ℂ) (a b : ℝ) (hx : ‖f x‖ ≤ a) (hy : ‖f y‖ ≤ b) :
      ‖(p : ℂ) * f x + (q : ℂ) * f y‖ ≤ p*a + q*b := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)
  have hs' : (p : ℂ) + q = 1 := by exact_mod_cast hs
  have hc' : (p : ℂ)*x + q*y = 0 := by exact_mod_cast hc
  have hv' : (p : ℂ)*x^2 + q*y^2 = V := by exact_mod_cast hv
  constructor
  · have h := hm (fun t => wave t - (1 + Complex.I*t)) _ _
      (norm_cexp_I_sub_lin_le x) (norm_cexp_I_sub_lin_le y)
    convert h using 1
    · unfold twoChar
      congr 1
      linear_combination hs' + Complex.I * hc'
    · linarith
  intro r hr hx hy
  have ht (t : ℝ) (h : |t| ≤ r) :
      ‖wave t - (1 + Complex.I*t - (t : ℂ)^2/2)‖ ≤ r*t^2 := by
    have hn : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
    have h1 := norm_cexp_sub_quad_le (show ‖Complex.I * (t : ℂ)‖ ≤ 1 by rw [hn]; exact h.trans hr)
    rw [hn, mul_pow, Complex.I_sq, neg_one_mul, neg_div, ← sub_eq_add_neg] at h1
    exact h1.trans (by rw [pow_succ, sq_abs, mul_comm]; gcongr)
  have h := hm (fun t => wave t - (1 + Complex.I*t - (t : ℂ)^2/2)) _ _ (ht x hx) (ht y hy)
  convert h using 1
  · unfold twoChar
    congr 1
    linear_combination hs' + Complex.I * hc' - hv'/2
  · rw [← hv]; ring

private def localChar (s v : ℝ) :=
  twoChar ((1-s)/2) ((1+s)/2) ((s+1)*v) ((s-1)*v)

private lemma localChar_error {s b : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) (hs : s^2 = 1-b^2)
    (v : ℝ) :
    ‖localChar s v‖ ≤ 1 ∧ ‖localChar s v - 1‖ ≤ (v*b)^2/2 ∧
    ∀ r : ℝ, r ≤ 1 → 2*|v| ≤ r →
      ‖localChar s v - (1 - ((v*b : ℝ) : ℂ)^2/2)‖ ≤ r * (v*b)^2 := by
  have hp : 0 ≤ (1-s)/2 := by linarith
  have hq : 0 ≤ (1+s)/2 := by linarith
  have ht : (1-s)/2 + (1+s)/2 = 1 := by ring
  have h := twoChar_error (x := (s+1)*v) (y := (s-1)*v) (V := (v*b)^2)
    hp hq ht (by ring) (by linear_combination -v^2 * hs)
  refine ⟨twoChar_norm hp hq ht _ _, h.1, fun r hr hv => ?_⟩
  rw [← Complex.ofReal_pow]
  apply h.2 _ hr <;> rw [abs_mul] <;> refine le_trans ?_ hv <;>
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

private lemma gaussian_error {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : s^2 = 1-b^2)
    (hb : |b| ≤ 1) (v : ℝ) :
    let V := (v*b)^2
    let e := ‖localChar s v - (Real.exp (-V/2) : ℂ)‖
    e ≤ V ∧ ∀ r : ℝ, r ≤ 1 → 2*|v| ≤ r → e ≤ 2*r*V := by
  intro V e
  have hv : 0 ≤ V := sq_nonneg _
  have h := localChar_error (by linarith : -1 ≤ s) hs1 hs v
  have hlow := Real.add_one_le_exp (-V/2)
  have hhigh := Real.exp_le_one_iff.mpr (show -V/2 ≤ 0 by linarith)
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (1 : ℂ) _).trans ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hhigh), Complex.ofReal_one]
    have h1 : ‖localChar s v - 1‖ ≤ V/2 := h.2.1
    linarith
  intro r hr hvr
  have h2 : V ≤ r := by
    have h1 : |v*b| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
    unfold V
    nlinarith [sq_abs (v*b), abs_nonneg (v*b)]
  have h3 := real_exp_le_quad (show |-(V : ℝ)/2| ≤ 1 by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ V/2)]; linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(1 - V/2 : ℝ) : ℂ) _).trans ?_
  have h4 : ‖localChar s v - (↑(1 - V/2 : ℝ) : ℂ)‖ ≤ r * V := by
    push_cast
    unfold V
    push_cast
    simpa using h.2.2 r hr hvr
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hv]

/-- Distribution of the normalized weighted Walsh level, with probabilities
given by Parseval for the square root of the product density. -/
def spectralLaw (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨∑ J, ENNReal.ofReal (spectralMass b J) • Measure.dirac (energy w b J), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (f := spectralMass b) (fun J _ => sq_nonneg _), spectralMass_sum hb,
      ENNReal.ofReal_one]⟩

lemma spectralLaw_real (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (U : Set ℝ)
    (hu : MeasurableSet U) :
    (spectralLaw w b hb : Measure ℝ).real U =
      ∑ J ∈ univ.filter (fun J => energy w b J ∈ U), spectralMass b J := by
  simp only [spectralLaw, ProbabilityMeasure.coe_mk, Measure.real_def, sum_apply,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ hu, Set.indicator, Pi.one_apply,
    mul_ite, mul_one, mul_zero, sum_filter]
  rw [ENNReal.toReal_sum (fun _ _ => by split <;> simp)]
  refine sum_congr rfl fun J _ => ?_
  split
  · exact ENNReal.toReal_ofReal (sq_nonneg _)
  · rfl

private lemma energy_sum (w b : I → ℝ) (J : Finset I) (t : ℝ) :
    t * energy w b J =
      (∑ i ∈ J, (coordS b i + 1) * (t * normWeight w b i)) +
      ∑ i ∈ Jᶜ, (coordS b i - 1) * (t * normWeight w b i) := by
  let g := fun i => (coordS b i - 1) * (t * normWeight w b i)
  have h : ∑ i, g i = -(t * totalS w b / totalT w b) := by
    unfold totalS totalW totalR
    rw [← sum_sub_distrib, mul_sum, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold g normWeight
    ring
  rw [← sum_add_sum_compl J g] at h
  have he : ∑ i ∈ J, (coordS b i + 1) * (t * normWeight w b i) =
      ∑ i ∈ J, (g i + 2 * t / totalT w b * w i) := by
    refine sum_congr rfl fun i _ => ?_
    unfold g normWeight
    ring
  rw [he, sum_add_distrib, ← mul_sum]
  change t * energy w b J = _ + ∑ i ∈ Jᶜ, g i
  unfold energy
  linear_combination -h

private lemma spectral_char (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    charFun (spectralLaw w b hb) t =
      ∏ i, localChar (coordS b i) (t * normWeight w b i) := by
  rw [charFun_apply_real]
  change (∫ x, Complex.exp (t * (x : ℂ) * Complex.I)
    ∂∑ J, ENNReal.ofReal (spectralMass b J) • Measure.dirac (energy w b J)) = _
  rw [integral_finsetSum_measure]
  · unfold localChar twoChar
    rw [Fintype.prod_add]
    refine sum_congr rfl fun J _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (show 0 ≤ spectralMass b J from sq_nonneg _),
      Complex.real_smul, spectralMass, walshCoeff_sqrtDensity_sq hb,
      ← prod_mul_prod_compl J, prod_mul_distrib, prod_mul_distrib]
    have hw : Complex.exp ((t : ℂ) * energy w b J * Complex.I) =
        (∏ i ∈ J, wave ((coordS b i + 1) * (t * normWeight w b i))) *
        ∏ i ∈ Jᶜ, wave ((coordS b i - 1) * (t * normWeight w b i)) := by
      rw [← Complex.ofReal_mul, energy_sum, Complex.ofReal_add, add_mul, Complex.exp_add]
      unfold wave
      simp_rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum]
      rw [mul_comm _ Complex.I, mul_comm _ Complex.I]
    have ha : (∏ i ∈ J, if i ∈ J then (1-coordS b i)/2 else (1+coordS b i)/2) =
        ∏ i ∈ J, (1-coordS b i)/2 :=
      prod_congr rfl fun i hi => ite_eq_left hi
    have hd : (∏ i ∈ Jᶜ, if i ∈ J then (1-coordS b i)/2 else (1+coordS b i)/2) =
        ∏ i ∈ Jᶜ, (1+coordS b i)/2 :=
      prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)
    rw [ha, hd, hw, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    ring
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The independent triangular-array CLT for the actual Walsh spectrum.
The proof never replaces the cost vector or discards deterministic signs. -/
theorem LawL.spectralCLT {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) :
    Tendsto (fun n => spectralLaw (w n) (b n) (hb n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  let v := fun n i => t * normWeight (w n) (b n) i
  let f := fun n i => localChar (coordS (b n) i) (v n i)
  let g := fun n i => (Real.exp (-(v n i * b n i)^2/2) : ℂ)
  have hg (n : ℕ) : ∏ i, g n i = charFun (gaussianReal 0 1) t := by
    have hs : (∑ i, -(v n i * b n i)^2/2) = -t^2/2 := by
      simp only [v, mul_pow, ← sum_div, sum_neg_distrib, mul_assoc, ← mul_sum,
        normWeight_variance (hT n), mul_one]
    unfold g
    rw [← Complex.ofReal_prod, ← Real.exp_sum, hs, Complex.ofReal_exp, charFun_gaussianReal]
    simp [neg_div]
  let C := 1 + 2 * |t| + t^2 + 4 * |t| * t^2
  have hc : 0 < C := by unfold C; positivity
  have hsum : Tendsto (fun n => ∑ i, ‖f n i - g n i‖) atTop (𝓝 0) := by
    refine h.small hT _ (fun n i => norm_nonneg _) C hc ?_ ?_
    · intro n i
      obtain ⟨hs0,hs1,hs⟩ := coordBounds (hb n) i
      refine (gaussian_error hs0 hs1 hs (hb n i) (v n i)).1.trans ?_
      unfold v
      rw [mul_pow, mul_pow, mul_assoc]
      have ht : t^2 ≤ C := by
        unfold C
        linarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    · intro δ hd hdC n i hi
      obtain ⟨hs0,hs1,hs⟩ := coordBounds (hb n) i
      have hv : |v n i| ≤ |t| * δ := by
        unfold v normWeight
        rw [abs_mul, abs_of_pos (div_pos (hw n i) (hT n))]
        exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_of_le_one_right hd.le hs1)) (abs_nonneg _)
      have hr : 2 * |t| * δ ≤ 1 := by
        have hδ := (le_div_iff₀ hc).mp hdC
        have ht : 2 * |t| ≤ C := by
          unfold C
          linarith [sq_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg t)]
        exact (mul_le_mul_of_nonneg_right ht hd.le).trans (by rwa [mul_comm])
      refine ((gaussian_error hs0 hs1 hs (hb n i) (v n i)).2 _ hr (by linarith)).trans ?_
      calc _ = 4 * |t| * t^2 * δ * (normWeight (w n) (b n) i ^ 2 * b n i ^ 2) := by
                unfold v; ring
           _ ≤ _ := by gcongr; unfold C; linarith [abs_nonneg t, sq_nonneg t]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with n hn
  change dist (charFun (spectralLaw (w n) (b n) (hb n)) t) (charFun (gaussianReal 0 1) t) < _
  rw [dist_eq_norm, spectral_char, ← hg n]
  refine lt_of_le_of_lt (norm_prod_sub_prod_le univ (f n) (g n) ?_ ?_) hn
  · intro i _
    obtain ⟨hs0,hs1,hs⟩ := coordBounds (hb n) i
    exact (localChar_error (by linarith : -1 ≤ coordS (b n) i) hs1 hs _).1
  · intro i _
    unfold g
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

#check LawL.spectralCLT
#print axioms LawL.spectralCLT

def lostMass (w b : I → ℝ) (z : ℝ) :=
  ∑ J ∈ univ.filter (fun J => z < energy w b J), spectralMass b J

private lemma gaussian_tail (z : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi z) = stdGaussianCDF (-z) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.real_def, measure_congr Ioi_ae_eq_Ici, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)), stdGaussianCDF_neg_eq]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, integral_const_mul]

theorem LawL.lostMass_limit {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (z : ℝ) :
    Tendsto (fun n => lostMass (w n) (b n) z) atTop (𝓝 (stdGaussianCDF (-z))) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have he : (gaussianReal 0 1) (frontier (Set.Ioi z)) = 0 := by simp
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (h.spectralCLT hw hb hT) (E := Set.Ioi z) he
  rw [← gaussian_tail]
  refine (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ioi z)) |>.comp ht).congr fun n => ?_
  exact spectralLaw_real (w n) (b n) (hb n) _ measurableSet_Ioi

#check LawL.lostMass_limit
#print axioms LawL.lostMass_limit

/-! ### Comparing the two unitary flows directly, including singular coordinates -/

private def swing (s v : ℝ) : ℂ := wave (s*v) * Real.sin v

private lemma swing_size (s v : ℝ) : ‖swing s v‖ ≤ |v| := by
  rw [swing, norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_abs

private lemma swing_close {s : ℝ} (hs : |s| ≤ 1) (v : ℝ) : ‖swing s v - v‖ ≤ 2*v^2 := by
  have h : |Real.sin v - v| ≤ v^2/2 := by
    have h1 := (Complex.abs_im_le_norm _).trans (norm_cexp_I_sub_lin_le v)
    rwa [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      Complex.sub_im, Complex.add_im, Complex.add_im, Complex.mul_I_im, Complex.mul_I_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.one_im, Complex.ofReal_re,
      zero_add, zero_add] at h1
  rw [swing]
  have h1 : ‖wave (s*v) - 1‖ ≤ |v| := by
    refine (norm_cexp_I_sub_one_le _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  rw [show wave (s*v) * (Real.sin v : ℂ) - v =
    (wave (s*v)-1)*Real.sin v + ((Real.sin v : ℂ)-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hh := mul_le_mul h1 (Real.abs_sin_le_abs (x := v)) (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_abs v]

private def overlap (s b v : ℝ) : ℂ :=
  let y := v*b/s
  localChar s v * localChar b y + (b * swing s v) * (s * swing b y)

private lemma overlap_error {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : s^2 = 1-b^2)
    (hb : |b| ≤ 1) (v : ℝ) :
    let V := (v*b)^2
    let e := ‖overlap s b v - 1‖
    e ≤ 2*V ∧ ∀ r : ℝ, r ≤ 1 → 0 < s → 2*|v| ≤ r*s → e ≤ 5*r*V := by
  intro V e
  let y := v*b/s
  let f := localChar s v
  let g := localChar b y
  let a := (b : ℂ) * swing s v
  let d := (s : ℂ) * swing b y
  let u := v*b
  have ha : ‖a‖ ≤ |u| := by
    unfold a u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm |v|]
    exact mul_le_mul_of_nonneg_left (swing_size _ _) (abs_nonneg _)
  have hy : |y*s| ≤ |u| := by
    unfold y u
    by_cases h : s = 0
    · rw [h, mul_zero, abs_zero]; exact abs_nonneg _
    · rw [div_mul_cancel₀ _ h]
  have hd : ‖d‖ ≤ |u| := by
    unfold d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ hy
    rw [abs_mul, mul_comm |y|]
    exact mul_le_mul_of_nonneg_left (swing_size _ _) (abs_nonneg _)
  obtain ⟨hf0,hf1,hf2⟩ := localChar_error (by linarith : -1 ≤ s) hs1 hs v
  obtain ⟨_,hg1,hg2⟩ := localChar_error (abs_le.mp hb).1 (abs_le.mp hb).2
    (show b^2 = 1-s^2 by linarith) y
  have hg1' : ‖g - 1‖ ≤ V/2 := hg1.trans (div_le_div_of_nonneg_right (sq_le_sq.mpr hy) (by norm_num))
  have hf1' : ‖f - 1‖ ≤ V/2 := hf1
  change ‖f * g + a * d - 1‖ ≤ _ ∧ _
  constructor
  · rw [show f*g + a*d - 1 = f*(g-1) + (f-1) + a*d by ring]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (show ‖f‖ ≤ 1 from hf0) hg1' (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul ha hd (norm_nonneg _) (abs_nonneg _)
    have hu : |u| * |u| = V := by rw [← sq, sq_abs]
    linarith
  intro r hr hspos hv
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith [abs_nonneg v] : 0 ≤ r*s) hspos
  have hx := hv.trans (mul_le_of_le_one_right hr0 hs1)
  have hy' : y*s = u := div_mul_cancel₀ _ hspos.ne'
  have hux : |u| ≤ |v| := by unfold u; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
  have hyy : 2*|y| ≤ r := by
    apply le_of_mul_le_mul_right _ hspos
    rw [mul_assoc, ← abs_of_nonneg hs0, ← abs_mul, hy', abs_of_nonneg hs0]
    linarith
  have hV : V ≤ r := by change u^2 ≤ r; nlinarith [abs_nonneg u, sq_abs u]
  have hsa : ‖a - (u : ℂ)‖ ≤ r*|u| := by
    rw [show a - (u : ℂ) = (b : ℂ) * (swing s v - v) by unfold a u; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (swing_close (by rwa [abs_of_nonneg hs0]) _) (abs_nonneg b)).trans ?_
    rw [show |u| = |v| * |b| by unfold u; rw [abs_mul], ← sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg v) (abs_nonneg b))]
  have hsd : ‖d - (u : ℂ)‖ ≤ r*|u| := by
    rw [← hy', show d - ((y*s : ℝ) : ℂ) = (s : ℂ) * (swing b y - y) by unfold d; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (swing_close hb _) (abs_nonneg s)).trans ?_
    rw [abs_mul, ← sq_abs y]
    nlinarith [mul_le_mul_of_nonneg_right hyy (mul_nonneg (abs_nonneg y) (abs_nonneg s))]
  have hf : ‖f - (1 - (u : ℂ)^2/2)‖ ≤ r*V := hf2 _ hr hx
  have hg : ‖g - (1 - (u : ℂ)^2/2)‖ ≤ r*V := by
    have ht := hg2 _ hr hyy
    rw [hy'] at ht
    exact ht
  change ‖f*g + a*d - 1‖ ≤ _
  rw [show f*g + a*d - 1 =
    (f - (1 - (u : ℂ)^2/2)) + (g - (1 - (u : ℂ)^2/2)) + (f-1)*(g-1) +
      (a-u)*d + (u : ℂ)*(d-u) by ring]
  have hmul : ‖(f-1)*(g-1)‖ ≤ r*V := by
    rw [norm_mul]
    refine (mul_le_mul hf1' hg1' (norm_nonneg _) (by unfold V; positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hV (show 0 ≤ V from sq_nonneg _)]
  have hu : |u|^2 = V := sq_abs _
  have had : ‖(a-u)*d‖ ≤ r*V := by
    rw [norm_mul]
    exact (mul_le_mul hsa hd (norm_nonneg _) (by positivity)).trans_eq (by rw [← hu]; ring)
  have hud : ‖(u : ℂ)*(d-u)‖ ≤ r*V := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hsd (abs_nonneg _)).trans_eq (by rw [← hu]; ring)
  have hsum := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    hf hg) hmul) had) hud
  exact hsum.trans_eq (by ring)

private lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, mul_add, Complex.exp_add]

private lemma wave_neg (v : ℝ) : wave (-v) = (starRingEnd ℂ) (wave v) := by
  simp [wave, ← Complex.exp_conj, mul_comm]

private lemma wave_formula (x : ℝ) : wave x = Real.cos x + Real.sin x * Complex.I := by
  rw [wave, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma char_formula (s v : ℝ) :
    localChar s v = wave (s*v) * (Real.cos v - Real.sin v * Complex.I * s) := by
  unfold localChar twoChar
  rw [add_mul, sub_mul, one_mul, sub_eq_add_neg (s*v), wave_add, wave_add, wave_formula v,
    wave_formula (-v), Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private def siteFlow (s b v : ℝ) (c : Bool) : ℂ :=
  wave (s*v) * (Real.cos v * (Real.sqrt (1 + b * sgn c) : ℂ) -
    Real.sin v * Complex.I * (Real.sqrt (1 - b * sgn c) : ℂ))

private def siteCross (s b v : ℝ) (c : Bool) : ℂ :=
  siteFlow s b v c * ((Real.sqrt (1+b*sgn c) : ℂ) * wave ((b-sgn c)*(v*b/s)))

set_option maxHeartbeats 800000 in
private lemma siteCross_eq {b : ℝ} (hb : |b| ≤ 1) (v : ℝ) :
    let s := Real.sqrt (1-b^2)
    (siteCross s b v true + siteCross s b v false) / 2 = overlap s b v := by
  intro s
  let y := v*b/s
  have hp : 0 ≤ 1 + b := by linarith [(abs_le.mp hb).1]
  have hm : 0 ≤ 1 - b := by linarith [(abs_le.mp hb).2]
  have hp' : (Real.sqrt (1+b) : ℂ)^2 = 1+b := by exact_mod_cast Real.sq_sqrt hp
  have hm' : (Real.sqrt (1-b) : ℂ)^2 = 1-b := by exact_mod_cast Real.sq_sqrt hm
  have hs : (Real.sqrt (1+b) : ℂ) * Real.sqrt (1-b) = s := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hp, show (1+b)*(1-b) = 1-b^2 by ring]
  have hc (u u' : ℂ) (hu : u*u' = s) (d : ℂ) (hd : u^2 = d) (a : ℝ) :
      wave (s*v) * (Real.cos v * u - Real.sin v * Complex.I * u') * (u * wave a) =
        wave (s*v) * (Real.cos v * d - Real.sin v * Complex.I * s) * wave a := by
    rw [← hd, ← hu]
    ring
  unfold siteCross siteFlow
  simp [sgn, ← sub_eq_add_neg, -Complex.ofReal_sin, -Complex.ofReal_cos]
  rw [hc _ _ hs _ hp', hc _ _ ((mul_comm _ _).trans hs) _ hm']
  change (_ * wave ((b-1)*y) + _ * wave ((b+1)*y)) / 2 =
    localChar s v * localChar b y + (b * swing s v) * (s * swing b y)
  unfold swing
  rw [char_formula, char_formula, sub_mul b 1 y, add_mul b 1 y, one_mul, sub_eq_add_neg (b*y),
    wave_add, wave_add, wave_formula y, wave_formula (-y), Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg]
  linear_combination -(b : ℂ) * s * wave (s*v) * Real.sin v * wave (b*y) * Real.sin y * Complex.I_sq

/-- The physical multiplication variable for the spectral generator (the
negative of the paper's X). A deterministic coordinate contributes zero. -/
def physical (w b : I → ℝ) (x : Cube I) : ℝ :=
  ∑ i, (bit i x - b i) * (normWeight w b i * b i / coordS b i)

private def applyWave (w b : I → ℝ) (F : ℝ → ℂ) (x : Cube I) : ℂ :=
  ∑ J, F (energy w b J) * ((walshCoeff (sqrtDensity b) J * walsh J x : ℝ) : ℂ)

private lemma flow_product (w b : I → ℝ) (t : ℝ) (x : Cube I) :
    applyWave w b (fun k => wave (t*k)) x =
      ∏ i, siteFlow (coordS b i) (b i) (t * normWeight w b i) (x i) := by
  let ζ := Complex.I * (↑(t / totalT w b) : ℂ)
  have h : applyWave w b (fun k => wave (t*k)) x =
      spectralApply w b (fun k => Complex.exp (ζ * k)) x := by
    unfold applyWave spectralApply
    refine sum_congr rfl fun J _ => ?_
    unfold wave energy ζ
    dsimp only
    push_cast
    ring
  rw [h, spectralApply_exp_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  let v := t * normWeight w b i
  have hz : ζ * w i = (v : ℂ) * Complex.I := by
    unfold ζ v normWeight
    push_cast
    ring
  have hs : ζ * ((w i * coordS b i : ℝ) : ℂ) = Complex.I * ((coordS b i * v : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← mul_assoc, hz, Complex.ofReal_mul (coordS b i) v]; ring
  rw [hs, hz, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rfl

private lemma flow_cross (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    unifAvg (fun x => applyWave w b (fun k => wave (t*k)) x *
      (starRingEnd ℂ) (sqrtDensity b x * wave (t * physical w b x))) =
    ∏ i, overlap (coordS b i) (b i) (t * normWeight w b i) := by
  let G := fun i => siteCross (coordS b i) (b i) (t * normWeight w b i)
  have he (x : Cube I) : applyWave w b (fun k => wave (t*k)) x *
      (starRingEnd ℂ) (sqrtDensity b x * wave (t * physical w b x)) =
      ∏ i, G i (x i) := by
    rw [flow_product, map_mul, Complex.conj_ofReal, ← wave_neg]
    have hp : wave (-(t * physical w b x)) =
        ∏ i, wave ((b i - bit i x) * (t * normWeight w b i * b i / coordS b i)) := by
      unfold wave physical
      rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, mul_sum, ← sum_neg_distrib]
      congr 3
      exact sum_congr rfl fun _ _ => by ring
    rw [hp, sqrtDensity, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [unifAvg_prod_factor G]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, ← div_eq_inv_mul]
  exact siteCross_eq (hb i) _

private lemma flow_cross_limit {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (t : ℝ) :
    Tendsto (fun n => unifAvg (fun x => applyWave (w n) (b n) (fun k => wave (t*k)) x *
      (starRingEnd ℂ) (sqrtDensity (b n) x * wave (t * physical (w n) (b n) x)))) atTop (𝓝 1) := by
  let v := fun n i => t * normWeight (w n) (b n) i
  let f := fun n i => overlap (coordS (b n) i) (b n i) (v n i) - 1
  let C := 1 + 2 * |t| + 2*t^2 + 10 * |t| * t^2
  have hc : 0 < C := by unfold C; positivity
  have hsum : Tendsto (fun n => ∑ i, ‖f n i‖) atTop (𝓝 0) := by
    refine h.small hT _ (fun n i => norm_nonneg _) C hc ?_ ?_
    · intro n i
      obtain ⟨hs0,hs1,hs⟩ := coordBounds (hb n) i
      refine (overlap_error hs0 hs1 hs (hb n i) (v n i)).1.trans ?_
      have ht : 2*t^2 ≤ C := by
        unfold C
        linarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg t)]
      unfold v
      rw [mul_pow, mul_pow, mul_assoc (t^2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    · intro δ hd hdC n i hi
      obtain ⟨hs0,hs1,hs⟩ := coordBounds (hb n) i
      have hw' : 0 < normWeight (w n) (b n) i := div_pos (hw n i) (hT n)
      have hspos : 0 < coordS (b n) i := pos_of_mul_pos_right (hw'.trans_le hi) hd.le
      have hr : 2 * |t| * δ ≤ 1 := by
        have hδ := (le_div_iff₀ hc).mp hdC
        have ht : 2 * |t| ≤ C := by
          unfold C
          linarith [sq_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg t)]
        exact (mul_le_mul_of_nonneg_right ht hd.le).trans (by rwa [mul_comm])
      have hv : 2 * |v n i| ≤ 2 * |t| * δ * coordS (b n) i := by
        unfold v
        rw [abs_mul, abs_of_pos hw', mul_assoc (2 * |t|), mul_assoc]
        gcongr
      refine ((overlap_error hs0 hs1 hs (hb n i) (v n i)).2 _ hr hspos hv).trans ?_
      calc _ = 10 * |t| * t^2 * δ * (normWeight (w n) (b n) i ^ 2 * b n i ^ 2) := by
                unfold v; ring
           _ ≤ _ := by gcongr; unfold C; linarith [abs_nonneg t, sq_nonneg t]
  have he := hsum.rexp.sub_const 1
  rw [Real.exp_zero, sub_self] at he
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, flow_cross _ _ (hb n)]
  have hh := (norm_prod_one_add_sub_one_le univ (f n)).trans_lt hn
  simpa [f, v] using hh

private lemma applyWave_norm (w b : I → ℝ) (F : ℝ → ℂ) :
    unifAvg (fun x => ‖applyWave w b F x‖^2) =
      ∑ J, ‖F (energy w b J)‖^2 * spectralMass b J := by
  let re := fun k => (F (k / totalT w b)).re
  let im := fun k => (F (k / totalT w b)).im
  have hp (x : Cube I) :
      ‖applyWave w b F x‖^2 =
        spectralApplyReal w b re x * spectralApplyReal w b re x +
        spectralApplyReal w b im x * spectralApplyReal w b im x := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [applyWave, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
      spectralApplyReal, re, im, energy, mul_assoc]
  simp_rw [hp]
  rw [unifAvg_add, walsh_parseval, walsh_parseval, ← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [walshCoeff_spectralApplyReal, walshCoeff_spectralApplyReal, Complex.sq_norm, Complex.normSq_apply]
  unfold re im energy spectralMass
  ring

private def discrepancy (w b : I → ℝ) (F : ℝ → ℂ) (x : Cube I) :=
  applyWave w b F x - sqrtDensity b x * F (physical w b x)

private lemma discrepancy_norm (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    unifAvg (fun x => ‖discrepancy w b (fun k => wave (t*k)) x‖^2) =
      1 + 1 - 2 * (unifAvg (fun x => applyWave w b (fun k => wave (t*k)) x *
        (starRingEnd ℂ) (sqrtDensity b x * wave (t * physical w b x)))).re := by
  let f := applyWave w b (fun k => wave (t*k))
  let g := fun x => (sqrtDensity b x : ℂ) * wave (t * physical w b x)
  have hf : unifAvg (fun x => ‖f x‖^2) = 1 := by
    unfold f
    rw [applyWave_norm]
    simp only [wave_norm, one_pow, one_mul, spectralMass_sum hb]
  have hg : unifAvg (fun x => ‖g x‖^2) = 1 := by
    simp only [g, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sqrtDensity_sq hb, unifAvg_prodDensity]
  have hfg (x : Cube I) : ‖f x - g x‖^2 =
      ‖f x‖^2 + ‖g x‖^2 - 2*(f x * (starRingEnd ℂ) (g x)).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.sq_norm]
  change unifAvg (fun x => ‖f x - g x‖^2) = _
  simp_rw [hfg]
  rw [unifAvg_sub, unifAvg_add, hf, hg, unifAvg_mul_left]
  simp only [unifAvg, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum, smul_eq_mul]
  rfl

private def Transfers {A : ℕ → Type} [∀ n, Fintype (A n)] (w b : ∀ n, A n → ℝ)
    (F : ℝ → ℂ) :=
  Tendsto (fun n => unifAvg (fun x => ‖discrepancy (w n) (b n) F x‖^2)) atTop (𝓝 0)

section Transfer
variable {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}

private lemma LawL.transfer_wave (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (t : ℝ) :
    Transfers w b (fun k => wave (t*k)) := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (flow_cross_limit h hw hb hT t)
  have ht := (he.const_mul 2).const_sub (1+1)
  rw [Complex.one_re, show (1:ℝ)+1-2*1=0 by norm_num] at ht
  exact ht.congr fun n => (discrepancy_norm _ _ (hb n) t).symm

private lemma Transfers.add {F G : ℝ → ℂ} (hf : Transfers w b F) (hg : Transfers w b G) :
    Transfers w b (fun k => F k + G k) := by
  have h := (Tendsto.add hf hg).const_mul 2
  rw [add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => unifAvg_nonneg fun x => sq_nonneg _) fun n => ?_
  dsimp only
  rw [← unifAvg_add, ← unifAvg_mul_left]
  refine unifAvg_mono fun x => ?_
  have he : discrepancy (w n) (b n) (fun k => F k + G k) x =
      discrepancy (w n) (b n) F x + discrepancy (w n) (b n) G x := by
    simp only [discrepancy, applyWave, add_mul, sum_add_distrib, mul_add]; ring
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖discrepancy (w n) (b n) F x‖ - ‖discrepancy (w n) (b n) G x‖)]

private lemma Transfers.scale {F : ℝ → ℂ} (hf : Transfers w b F) (c : ℂ) :
    Transfers w b (fun k => c * F k) := by
  have ht := Tendsto.const_mul (‖c‖^2) hf
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [← unifAvg_mul_left]
  congr 1
  ext x
  have he : discrepancy (w n) (b n) (fun k => c * F k) x =
      c * discrepancy (w n) (b n) F x := by
    simp only [discrepancy, applyWave, mul_assoc, ← mul_sum]; ring
  rw [he, norm_mul, mul_pow]

private lemma LawL.transfer_sine (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (z a : ℝ) (p : Polynomial ℝ) :
    Transfers w b (fun k => ↑(p.eval (Real.sin (a*(k-z))) : ℝ)) := by
  suffices ∀ t, Transfers w b (fun k => wave (t*k) * p.eval (Real.sin (a*(k-z)))) by
    simpa [wave] using this 0
  induction p using Polynomial.induction_on with
  | C c =>
    intro t
    simpa [mul_comm] using (h.transfer_wave hw hb hT t).scale (c : ℂ)
  | add p q hp hq =>
    intro t
    simpa [mul_add] using (hp t).add (hq t)
  | monomial n c ih =>
    intro t
    let d := Complex.I / 2
    have hc (k : ℝ) :
        wave (t*k) * (Real.sin (a*(k-z)) : ℂ) =
        -d * wave (-(a*z)) * wave ((t+a)*k) + d * wave (a*z) * wave ((t-a)*k) := by
      rw [add_mul, sub_mul, sub_eq_add_neg (t*k), wave_add, wave_add]
      have h1 : wave (-(a*z)) * wave (a*k) = wave (a*(k-z)) := by
        rw [← wave_add, show -(a*z)+a*k = a*(k-z) by ring]
      have h2 : wave (a*z) * wave (-(a*k)) = wave (-(a*(k-z))) := by
        rw [← wave_add, show a*z+-(a*k) = -(a*(k-z)) by ring]
      have h3 : -d*wave (a*(k-z)) + d*wave (-(a*(k-z))) = (Real.sin (a*(k-z)) : ℂ) := by
        rw [wave_formula, wave_formula, Real.cos_neg, Real.sin_neg]
        unfold d
        rw [Complex.ofReal_neg]
        linear_combination -(Real.sin (a*(k-z)) : ℂ) * Complex.I_sq
      rw [← h3, ← h1, ← h2]
      ring
    have ht := ((ih (t+a)).scale (-d * wave (-(a*z)))).add ((ih (t-a)).scale (d * wave (a*z)))
    convert ht using 1
    ext k
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_succ, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (c : ℂ) * (Real.sin (a*(k-z)) : ℂ)^n * hc k
end Transfer

/-! ### A globally bounded trigonometric approximation of the cut -/

private def tailSet (z : ℝ) (n : ℕ) : Set ℝ :=
  {x | |x-z| ≤ ((n:ℝ)+1)⁻¹ ∨ (n:ℝ)+1 ≤ |x-z|}

private lemma tailSet_closed (z : ℝ) (n : ℕ) : IsClosed (tailSet z n) :=
  (isClosed_le (by fun_prop : Continuous (fun x => |x-z|)) continuous_const).union
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x => |x-z|)))

private lemma tailSet_small (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ {ν : ℕ → ProbabilityMeasure ℝ},
      Tendsto ν atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) →
      ∀ᶠ n in atTop, (ν n : Measure ℝ).real (tailSet z m) < ε := by
  let μ := gaussianReal 0 1
  have hmono : Antitone (tailSet z) := by
    intro m n hmn x hx
    have hm : (m:ℝ)+1 ≤ (n:ℝ)+1 := by gcongr
    rcases hx with hx|hx
    · exact Or.inl (hx.trans (inv_anti₀ (by positivity) hm))
    · exact Or.inr (hm.trans hx)
  have he : μ (⋂ n, tailSet z n) = 0 := by
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    refine measure_mono_null ?_ (measure_singleton z)
    intro x hx
    by_contra hne
    have hp : 0 < |x-z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (max |x-z| (|x-z|⁻¹))
    have hl := (le_max_left _ _).trans_lt hn
    have hr := (le_max_right _ _).trans_lt hn
    rcases Set.mem_iInter.mp hx n with h1|h2
    · exact (not_lt.mpr h1) ((inv_lt_comm₀ (by positivity) hp).mpr (by linarith))
    · linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (tailSet_closed z n).measurableSet.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [he] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨m, fun {ν} hν => ?_⟩
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (tailSet_closed z m)
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hm)] with n hn
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hn) ENNReal.ofReal_ne_top).mpr hn |>.trans_eq
    (ENNReal.toReal_ofReal hε.le)

def cut (z k : ℝ) : ℝ := if z < k then 0 else 1

private lemma sine_approx (z : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (p : Polynomial ℝ),
      (∀ k, |p.eval (Real.sin (a*(k-z)))| ≤ 1) ∧
      ∀ k ∉ tailSet z m, |cut z k - p.eval (Real.sin (a*(k-z)))| ≤ ε := by
  let M := (m:ℝ)+1
  let a := M⁻¹
  have hM : 1 ≤ M := by unfold M; simp
  have hMp : 0 < M := by linarith
  have ha : 0 < a := inv_pos.mpr hMp
  have haM : a * M = 1 := inv_mul_cancel₀ hMp.ne'
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hM
  let c := Real.sin (a*a)
  have hpi := Real.two_le_pi
  have h1 : a*a ≤ 1 := by nlinarith
  have h2 : 0 < a*a := by positivity
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
  let f := fun y : ℝ => min 1 (max 0 (-y / c))
  let η := ε/2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
    (by unfold f; fun_prop) η hη
  let q := Polynomial.C ((1+η)⁻¹) * p
  have hq (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
      |q.eval x| ≤ 1 ∧ |f x - q.eval x| ≤ ε := by
    have hf : 0 ≤ f x := le_min zero_le_one (le_max_left _ _)
    have hf1 : f x ≤ 1 := min_le_left _ _
    obtain ⟨hl,hr⟩ := abs_lt.mp (hp x hx)
    have he : q.eval x * (1+η) = p.eval x := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C]; field_simp
    have h0 : 0 < 1+η := by positivity
    have hq0 : |q.eval x| ≤ 1 := by
      apply le_of_mul_le_mul_right _ h0
      rw [← abs_of_pos h0, ← abs_mul, he, abs_of_pos h0]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hq0, ?_⟩
    have hη' : η = ε/2 := rfl
    have hw := mul_le_mul_of_nonneg_right (abs_le.mp hq0).2 hη.le
    have hw' := mul_le_mul_of_nonneg_right (abs_le.mp hq0).1 hη.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨a,q, fun k => (hq _ (abs_le.mp (Real.abs_sin_le_one _))).1, fun k hk => ?_⟩
  have hk' : a < |k-z| ∧ |k-z| < M := by
    change ¬ (|k-z| ≤ a ∨ M ≤ |k-z|) at hk
    exact ⟨lt_of_not_ge (not_or.mp hk).1, lt_of_not_ge (not_or.mp hk).2⟩
  have hv : |a*(k-z)| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hk'.2.le ha.le).trans_eq haM
  have hr := abs_le.mp hv
  have hmem : a*(k-z) ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have he : cut z k = f (Real.sin (a*(k-z))) := by
    unfold cut f
    split
    · next h =>
      have ht : 0 < Real.sin (a*(k-z)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos ha (sub_pos.mpr h)) (by linarith [hr.2])
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hc.le),
        min_eq_right zero_le_one]
    · next h =>
      have ht : a*(k-z) ≤ -(a*a) := by
        have hh := hk'.1
        rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))] at hh
        nlinarith
      have hs := Real.strictMonoOn_sin.monotoneOn hmem
        (show -(a*a) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩) ht
      rw [Real.sin_neg] at hs
      have hy : 1 ≤ -Real.sin (a*(k-z)) / c := (one_le_div hc).mpr (by unfold c; linarith)
      rw [min_eq_left (hy.trans (le_max_right _ _))]
  rw [he]
  exact (hq _ (abs_le.mp (Real.abs_sin_le_one _))).2

/-- Orthogonal projection of the square root onto levels of actual cost at most
`(S + zT)/2`, retaining equality at the endpoint. -/
def criticalProjection (w b : I → ℝ) (z : ℝ) : Cube I → ℝ :=
  spectralApplyReal w b (fun k => cut z (k / totalT w b))

private lemma cut_wave (w b : I → ℝ) (z : ℝ) (x : Cube I) :
    (criticalProjection w b z x : ℂ) = applyWave w b (fun k => (cut z k : ℂ)) x := by
  simp only [criticalProjection, spectralApplyReal, applyWave, energy,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]

private def overshoot (w b : I → ℝ) (z : ℝ) (x : Cube I) :=
  max 0 (|criticalProjection w b z x| - sqrtDensity b x)

private lemma cut_wave_bound (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (z : ℝ)
    (m : ℕ) {ε : ℝ} (F : ℝ → ℂ) (hf : ∀ k, ‖F k‖ ≤ 1)
    (hε : ∀ k ∉ tailSet z m, ‖(cut z k : ℂ) - F k‖ ≤ ε) :
    unifAvg (fun x => ‖(criticalProjection w b z x : ℂ) -
      sqrtDensity b x * F (physical w b x)‖ ^ 2) ≤
      2 * ((ε^2 + 4 * (spectralLaw w b hb : Measure ℝ).real (tailSet z m)) +
        unifAvg (fun x => ‖discrepancy w b F x‖^2)) := by
  let G := fun k => (cut z k : ℂ) - F k
  have hpoint (x : Cube I) : ‖(criticalProjection w b z x : ℂ) -
      sqrtDensity b x * F (physical w b x)‖ ^ 2 ≤
      2 * (‖applyWave w b G x‖^2 + ‖discrepancy w b F x‖^2) := by
    have he : (criticalProjection w b z x : ℂ) =
        applyWave w b G x + discrepancy w b F x + sqrtDensity b x * F (physical w b x) := by
      rw [cut_wave]
      simp only [applyWave, discrepancy, G, sub_mul, sum_sub_distrib]
      ring
    rw [he, add_sub_cancel_right]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖applyWave w b G x‖ - ‖discrepancy w b F x‖)]
  refine (unifAvg_mono hpoint).trans ?_
  rw [unifAvg_mul_left, unifAvg_add, applyWave_norm, spectralLaw_real _ _ _ _ (tailSet_closed _ _).measurableSet]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
  conv_rhs => lhs; rw [← mul_one (ε^2), ← spectralMass_sum hb]
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  let k := energy w b J
  have hm : 0 ≤ spectralMass b J := sq_nonneg _
  split
  · have hc : ‖(cut z k : ℂ)‖ ≤ 1 := by unfold cut; split <;> simp
    have hG : ‖G k‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf k])
    have hG' : ‖G k‖^2 ≤ 4 := by nlinarith [norm_nonneg (G k)]
    exact (mul_le_mul_of_nonneg_right hG' hm).trans (le_add_of_nonneg_left (by positivity))
  · next hk =>
    rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hε _ hk) 2) hm

/-- The projection can only exceed the original square root by a vanishing
amount in L². This one-sided estimate suffices for the sharp upper constants. -/
theorem LawL.projection_overshoot {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (z : ℝ) :
    Tendsto (fun n => unifAvg (fun x =>
      max 0 (|criticalProjection (w n) (b n) z x| - sqrtDensity (b n) x) ^ 2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : 0 < ε/16 := by positivity
  obtain ⟨m,hm⟩ := tailSet_small z h0
  obtain ⟨a,p,hp,hp'⟩ := sine_approx z m (Real.sqrt_pos.mpr h0)
  let F := fun k => (↑(p.eval (Real.sin (a*(k-z))) : ℝ) : ℂ)
  have ht : Transfers w b F := h.transfer_sine hw hb hT z a p
  unfold Transfers at ht
  filter_upwards [hm (h.spectralCLT hw hb hT), ht.eventually (gt_mem_nhds h0)] with n hn ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unifAvg_nonneg fun x => sq_nonneg _)]
  have hf (k : ℝ) : ‖F k‖ ≤ 1 := by
    rw [show F k = (↑(p.eval (Real.sin (a*(k-z))) : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact hp k
  have hε' (k : ℝ) (hk : k ∉ tailSet z m) :
      ‖(cut z k : ℂ) - F k‖ ≤ Real.sqrt (ε/16) := by
    unfold F
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hp' k hk
  refine lt_of_le_of_lt ((unifAvg_mono fun x => ?_).trans
    (cut_wave_bound (w n) (b n) (hb n) z m F hf hε')) ?_
  · refine pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) ?_) 2
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sqrtDensity_nonneg (b n) x)]
    exact sub_le_sub_left (mul_le_of_le_one_right (sqrtDensity_nonneg (b n) x) (hf _)) _
  · rw [Real.sq_sqrt h0.le]
    linarith

#check LawL.projection_overshoot
#print axioms LawL.projection_overshoot

/-! ### Exact support, normalization, and error at the critical budget -/

def projectedDensity (w b : I → ℝ) (z : ℝ) (x : Cube I) := criticalProjection w b z x ^ 2

lemma projectedDensity_mass (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (z : ℝ) :
    unifAvg (projectedDensity w b z) = 1 - lostMass w b z := by
  unfold projectedDensity
  simp only [sq, walsh_parseval, criticalProjection, walshCoeff_spectralApplyReal]
  rw [← spectralMass_sum hb, lostMass, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  unfold energy cut spectralMass
  split <;> ring

lemma projectedDensity_degree {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < totalT w b)
    (z : ℝ) : HasWeightedDeg w (totalS w b + z * totalT w b) (projectedDensity w b z) := by
  let d := totalS w b + z * totalT w b
  have hdeg : HasWeightedDeg w (d/2) (criticalProjection w b z) := by
    intro J hJ
    rw [criticalProjection, walshCoeff_spectralApplyReal, cut, ite_eq_left, zero_mul]
    rw [lt_div_iff₀ hT]
    unfold d at hJ
    linarith
  have h := hasWeightedDeg_mul (fun i => (hw i).le) hdeg hdeg
  rw [add_halves] at h
  unfold projectedDensity
  simp only [sq]
  exact h

lemma projectedDensity_mass_pos {w b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (hT : 0 < totalT w b)
    {z : ℝ} (hd : 0 ≤ totalS w b + z * totalT w b) :
    0 < unifAvg (projectedDensity w b z) := by
  unfold projectedDensity
  simp only [sq, walsh_parseval]
  simp only [← sq]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun J => walshCoeff (criticalProjection w b z) J ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ ∅))
  rw [criticalProjection, walshCoeff_spectralApplyReal, cut, ite_eq_right, one_mul,
    walshCoeff_sqrtDensity_sq hb]
  · exact prod_pos fun i _ => by
      simp only [notMem_empty, ↓reduceIte]
      have := (coordBounds hb i).1
      positivity
  · rw [sum_empty, lt_div_iff₀ hT]
    linarith

private lemma avg_cauchy (f g : Cube I → ℝ) :
    unifAvg (fun x => f x*g x) ^ 2 ≤ unifAvg (fun x => f x^2) * unifAvg (fun x => g x^2) := by
  simp only [unifAvg, smul_eq_mul, mul_pow]
  rw [mul_mul_mul_comm _ (∑ x, f x ^ 2), ← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ f g) (sq_nonneg _)

lemma projectedDensity_error (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (z : ℝ) :
    unifAvg (fun x => |projectedDensity w b z x - prodDensity b x|) ≤
      lostMass w b z + 4 * Real.sqrt (unifAvg (fun x =>
        max 0 (|criticalProjection w b z x| - sqrtDensity b x) ^ 2)) := by
  let f := fun x => |criticalProjection w b z x|
  let g := overshoot w b z
  have he (x : Cube I) : |projectedDensity w b z x - prodDensity b x| ≤
      prodDensity b x - projectedDensity w b z x + 4 * (f x * g x) := by
    have hf : 0 ≤ f x := abs_nonneg _
    have hg : 0 ≤ g x := le_max_left _ _
    have hg' : f x - sqrtDensity b x ≤ g x := le_max_right _ _
    have hsq : projectedDensity w b z x = f x ^ 2 := (sq_abs _).symm
    rw [hsq, ← sqrtDensity_sq hb]
    refine abs_le.mpr ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (f x - sqrtDensity b x), mul_le_mul_of_nonneg_left hg' hf]
  have hu : unifAvg (fun x => f x^2) ≤ 1 := by
    have hm : 0 ≤ lostMass w b z := sum_nonneg fun _ _ => sq_nonneg _
    simp only [f, sq_abs]
    exact (projectedDensity_mass w b hb z).le.trans (sub_le_self _ hm)
  have hfg : unifAvg (fun x => f x * g x) ≤ Real.sqrt (unifAvg (fun x => g x^2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact (avg_cauchy f g).trans (mul_le_of_le_one_left
      (unifAvg_nonneg fun x => sq_nonneg _) hu)
  refine (unifAvg_mono he).trans ?_
  rw [unifAvg_add, unifAvg_sub, unifAvg_mul_left, unifAvg_prodDensity,
    projectedDensity_mass w b hb z, sub_sub_cancel]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hfg (by norm_num)) _

/-- Normalizing the projected square preserves its actual support and at
most doubles the L¹ error. -/
lemma projectedDensity_normalized {w b : I → ℝ} (hw : ∀ i, 0 < w i)
    (hb : ∀ i, |b i| ≤ 1) (hT : 0 < totalT w b)
    {z : ℝ} (hd : 0 ≤ totalS w b + z * totalT w b) :
    let g := projectedDensity w b z
    let f := fun x => (unifAvg g)⁻¹ * g x
    Feasible .prob w (totalS w b + z * totalT w b) f ∧
      unifAvg (fun x => |f x - prodDensity b x|) ≤ 2 * unifAvg (fun x => |g x - prodDensity b x|) := by
  intro g f
  have hp : 0 < unifAvg g := projectedDensity_mass_pos hb hT hd
  refine ⟨⟨?_, fun x => mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _), ?_⟩,
    l1_normalize_le (fun _ => sq_nonneg _) (unifAvg_prodDensity b) hp⟩
  · intro J hJ
    unfold walshCoeff f
    simp only [mul_assoc, unifAvg_mul_left]
    change (unifAvg g)⁻¹ * walshCoeff g J = 0
    rw [show walshCoeff g J = 0 from projectedDensity_degree hw hT z J hJ, mul_zero]
  · unfold f
    rw [unifAvg_mul_left, inv_mul_cancel₀ hp.ne']

lemma projected_upper {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (hT : 0 < totalT w b) {z : ℝ} (hd : 0 ≤ totalS w b + z * totalT w b)
    (conv : Convention) :
    approxError conv w b (totalS w b + z * totalT w b) ≤ limitFactor conv *
      (lostMass w b z + 4 * Real.sqrt (unifAvg (fun x =>
        max 0 (|criticalProjection w b z x| - sqrtDensity b x) ^ 2))) := by
  have h := projectedDensity_error w b hb z
  have hp := projectedDensity_normalized hw hb hT hd
  have hn : Feasible .nonneg w (totalS w b + z * totalT w b) (projectedDensity w b z) :=
    ⟨projectedDensity_degree hw hT z, fun _ => sq_nonneg _⟩
  cases conv with
  | unconstrained =>
    rw [limitFactor, one_mul]
    exact (approxError_le_of_feasible (feasible_unconstrained_of hn)).trans h
  | nonneg =>
    rw [limitFactor, one_mul]
    exact (approxError_le_of_feasible hn).trans h
  | massOne | prob =>
    rw [limitFactor]
    exact (approxError_le_of_feasible (feasible_of_prob hp.1)).trans
      (hp.2.trans (mul_le_mul_of_nonneg_left h (by norm_num)))

section Forward
variable {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}

lemma LawL.budget_nonneg (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (z : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ totalS (w n) (b n) + z * totalT (w n) (b n) := by
  filter_upwards [(h.center hw hb hT).eventually (eventually_ge_atTop (-z))] with n hn
  have := (le_div_iff₀ (hT n)).mp hn
  linarith

/-- Sharp upper half of the forward Gaussian law for all four conventions,
without any auxiliary regularity, common ratio bound or sign assumption. -/
theorem LawL.forward_upper (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (conv : Convention) (z : ℝ) {r : ℝ}
    (hr : limitFactor conv * stdGaussianCDF (-z) < r) :
    ∀ᶠ n in atTop, approxError conv (w n) (b n)
      (totalS (w n) (b n) + z * totalT (w n) (b n)) < r := by
  have ht := ((h.lostMass_limit hw hb hT z).add
    ((h.projection_overshoot hw hb hT z).sqrt.const_mul 4)).const_mul (limitFactor conv)
  rw [Real.sqrt_zero, mul_zero, add_zero] at ht
  filter_upwards [h.budget_nonneg hw hb hT z, ht.eventually (gt_mem_nhds hr)] with n hd hn
  exact (projected_upper (hw n) (hb n) (hT n) hd conv).trans_lt hn
end Forward

#check LawL.forward_upper
#print axioms LawL.forward_upper

/-! ### The physical central limit theorem and high-cost duality -/

private def physicalMass (b : I → ℝ) (x : Cube I) : ℝ :=
  (Fintype.card (Cube I) : ℝ)⁻¹ * prodDensity b x

private lemma physicalMass_nonneg {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (x : Cube I) :
    0 ≤ physicalMass b x :=
  mul_nonneg (inv_nonneg.mpr (card_cube_pos I).le) (prodDensity_nonneg hb x)

private lemma physicalMass_sum (b : I → ℝ) : ∑ x, physicalMass b x = 1 := by
  unfold physicalMass
  rw [← mul_sum]
  exact unifAvg_prodDensity b

private def physicalLaw (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨∑ x, ENNReal.ofReal (physicalMass b x) • Measure.dirac (physical w b x), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => physicalMass_nonneg hb x), physicalMass_sum,
      ENNReal.ofReal_one]⟩

private lemma physical_char (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    charFun (physicalLaw w b hb) t =
      unifAvg (fun x => (prodDensity b x : ℂ) * wave (t * physical w b x)) := by
  rw [charFun_apply_real]
  change (∫ x, Complex.exp (t * (x : ℂ) * Complex.I)
    ∂∑ x, ENNReal.ofReal (physicalMass b x) • Measure.dirac (physical w b x)) = _
  rw [integral_finsetSum_measure]
  · unfold unifAvg
    rw [Complex.real_smul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (physicalMass_nonneg hb x),
      Complex.real_smul, physicalMass, Complex.ofReal_mul, wave, Complex.ofReal_mul, mul_comm Complex.I,
      mul_assoc]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma spectral_char_inner (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    charFun (spectralLaw w b hb) t =
      unifAvg (fun x => (sqrtDensity b x : ℂ) * applyWave w b (fun k => wave (t*k)) x) := by
  rw [charFun_apply_real]
  change (∫ x, Complex.exp (t * (x : ℂ) * Complex.I)
    ∂∑ J, ENNReal.ofReal (spectralMass b J) • Measure.dirac (energy w b J)) = _
  rw [integral_finsetSum_measure]
  · simp only [applyWave, mul_sum, unifAvg_sum]
    refine sum_congr rfl fun J _ => ?_
    have he (x : Cube I) :
        (sqrtDensity b x : ℂ) * (wave (t * energy w b J) *
          ((walshCoeff (sqrtDensity b) J * walsh J x : ℝ) : ℂ)) =
        (wave (t * energy w b J) * walshCoeff (sqrtDensity b) J) *
          ((sqrtDensity b x * walsh J x : ℝ) : ℂ) := by push_cast; ring
    simp_rw [he]
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (show 0 ≤ spectralMass b J from sq_nonneg _), Complex.real_smul, spectralMass,
      wave, Complex.ofReal_mul, mul_comm Complex.I]
    unfold unifAvg
    rw [← mul_sum, ← Complex.ofReal_sum, Complex.real_smul, Complex.ofReal_pow]
    unfold walshCoeff unifAvg
    rw [smul_eq_mul, Complex.ofReal_mul]
    ring
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma physical_char_diff (w b : I → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    dist (charFun (physicalLaw w b hb) t) (charFun (spectralLaw w b hb) t) ≤
      Real.sqrt (unifAvg (fun x => ‖discrepancy w b (fun k => wave (t*k)) x‖^2)) := by
  rw [dist_comm, dist_eq_norm, spectral_char_inner, physical_char, ← unifAvg_sub]
  refine (norm_unifAvg_le _).trans ?_
  let D := discrepancy w b (fun k => wave (t*k))
  have he (x : Cube I) : ‖(sqrtDensity b x : ℂ) * applyWave w b (fun k => wave (t*k)) x -
      (prodDensity b x : ℂ) * wave (t * physical w b x)‖ = sqrtDensity b x * ‖D x‖ := by
    rw [show (sqrtDensity b x : ℂ) * applyWave w b (fun k => wave (t*k)) x -
        (prodDensity b x : ℂ) * wave (t * physical w b x) = sqrtDensity b x * D x by
          rw [← sqrtDensity_sq hb, Complex.ofReal_pow]; unfold D discrepancy; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrtDensity_nonneg b x)]
  simp_rw [he]
  refine Real.le_sqrt_of_sq_le ?_
  have h := avg_cauchy (sqrtDensity b) (fun x => ‖D x‖)
  simp only [sqrtDensity_sq hb, unifAvg_prodDensity, one_mul] at h
  exact h

private lemma physicalCLT {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) :
    Tendsto (fun n => physicalLaw (w n) (b n) (hb n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have ht := h.transfer_wave hw hb hT t
  unfold Transfers at ht
  have he := ht.sqrt
  rw [Real.sqrt_zero] at he
  have hs := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h.spectralCLT hw hb hT) t
  rw [Metric.tendsto_nhds] at hs ⊢
  intro ε hε
  have h2 : 0 < ε/2 := by positivity
  filter_upwards [he.eventually (gt_mem_nhds h2), hs _ h2] with n hn hn'
  refine (dist_triangle _ (charFun (spectralLaw (w n) (b n) (hb n)) t) _).trans_lt ?_
  exact (add_lt_add ((physical_char_diff _ _ (hb n) t).trans_lt hn) hn').trans_eq (add_halves ε)

/-- In the physical basis, including deterministic signs and arbitrary signed
biases, the event corresponding to discarded spectral levels has Gaussian mass. -/
theorem LawL.physical_tail {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (z : ℝ) :
    Tendsto (fun n => unifAvg (fun x => prodDensity (b n) x *
      (if z < physical (w n) (b n) x then 1 else 0))) atTop (𝓝 (stdGaussianCDF (-z))) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have he : (gaussianReal 0 1) (frontier (Set.Ioi z)) = 0 := by simp
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (physicalCLT h hw hb hT) (E := Set.Ioi z) he
  rw [← gaussian_tail]
  refine (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ioi z)) |>.comp ht).congr fun n => ?_
  change ((physicalLaw (w n) (b n) (hb n) : Measure ℝ) (Set.Ioi z)).toReal = _
  simp only [physicalLaw, ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator, Pi.one_apply, Set.mem_Ioi,
    mul_ite, mul_one, mul_zero, unifAvg, mul_sum]
  rw [ENNReal.toReal_sum (fun _ _ => by split <;> simp)]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact ENNReal.toReal_ofReal (physicalMass_nonneg (hb n) x)
  · rfl

#check LawL.physical_tail
#print axioms LawL.physical_tail

/-- The full sharp-cut projection comparison, in L² on the uniform cube.
`physical` has the sign of the normalized Walsh level rather than its negative. -/
theorem LawL.projection_limit {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (z : ℝ) :
    Tendsto (fun n => unifAvg (fun x => (criticalProjection (w n) (b n) z x -
      sqrtDensity (b n) x * cut z (physical (w n) (b n) x)) ^ 2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : 0 < ε/64 := by positivity
  obtain ⟨m,hm⟩ := tailSet_small z h0
  obtain ⟨a,p,hp,hp'⟩ := sine_approx z m (Real.sqrt_pos.mpr h0)
  let g := fun k => p.eval (Real.sin (a*(k-z)))
  let F := fun k => (g k : ℂ)
  have ht : Transfers w b F := h.transfer_sine hw hb hT z a p
  unfold Transfers at ht
  filter_upwards [hm (h.spectralCLT hw hb hT), hm (physicalCLT h hw hb hT),
    ht.eventually (gt_mem_nhds h0)] with n hn hn' ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unifAvg_nonneg fun x => sq_nonneg _)]
  let X := physical (w n) (b n)
  let u := sqrtDensity (b n)
  let v := criticalProjection (w n) (b n) z
  have hf (k : ℝ) : ‖F k‖ ≤ 1 := by
    unfold F
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hp k
  have hε' (k : ℝ) (hk : k ∉ tailSet z m) :
      ‖(cut z k : ℂ) - F k‖ ≤ Real.sqrt (ε/64) := by
    unfold F
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hp' k hk
  have h1 : unifAvg (fun x => (v x - u x * g (X x))^2) ≤ 12 * (ε/64) := by
    have hv := cut_wave_bound (w n) (b n) (hb n) z m F hf hε'
    simp only [F, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0.le] at hv
    refine hv.trans ?_
    unfold F at ht'
    linarith
  have h2 : unifAvg (fun x => (u x * g (X x) - u x * cut z (X x))^2) ≤ 5 * (ε/64) := by
    have hμ : (physicalLaw (w n) (b n) (hb n) : Measure ℝ).real (tailSet z m) =
        unifAvg (fun x => if X x ∈ tailSet z m then prodDensity (b n) x else 0) := by
      simp only [physicalLaw, ProbabilityMeasure.coe_mk, Measure.real_def, sum_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (tailSet_closed z m).measurableSet, Set.indicator,
        Pi.one_apply, mul_ite, mul_one, mul_zero, unifAvg, mul_sum, X]
      rw [ENNReal.toReal_sum (fun _ _ => by split <;> simp)]
      refine sum_congr rfl fun x _ => ?_
      split
      · exact ENNReal.toReal_ofReal (physicalMass_nonneg (hb n) x)
      · rfl
    rw [hμ] at hn'
    have he (x : Cube (A n)) :
        (u x * g (X x) - u x * cut z (X x)) ^ 2 ≤
          ε/64 * prodDensity (b n) x +
          4 * (if X x ∈ tailSet z m then prodDensity (b n) x else 0) := by
      rw [← mul_sub, mul_pow, show u x ^ 2 = _ from sqrtDensity_sq (hb n) x, mul_comm]
      have hm' := prodDensity_nonneg (hb n) x
      split
      · have hc : |cut z (X x)| ≤ 1 := by unfold cut; split <;> simp
        have hh : |g (X x) - cut z (X x)| ≤ 2 :=
          (abs_sub _ _).trans (by unfold g; linarith [hp (X x)])
        have hsq : (g (X x) - cut z (X x))^2 ≤ 4 :=
          by nlinarith [sq_abs (g (X x) - cut z (X x)), abs_nonneg (g (X x) - cut z (X x))]
        exact (mul_le_mul_of_nonneg_right hsq hm').trans (le_add_of_nonneg_left (by positivity))
      · next hx =>
        rw [mul_zero, add_zero]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hp' (X x) hx) 2
        rw [abs_sub_comm, sq_abs, Real.sq_sqrt h0.le] at hsq
        exact mul_le_mul_of_nonneg_right hsq hm'
    refine (unifAvg_mono he).trans ?_
    rw [unifAvg_add, unifAvg_mul_left, unifAvg_mul_left, unifAvg_prodDensity]
    linarith
  have hh (x : Cube (A n)) :
      (v x - u x * cut z (X x)) ^ 2 ≤
      2 * ((v x - u x * g (X x)) ^ 2 + (u x * g (X x) - u x * cut z (X x)) ^ 2) := by
    nlinarith [sq_nonneg (v x - 2*u x*g (X x) + u x*cut z (X x))]
  refine lt_of_le_of_lt (unifAvg_mono hh) ?_
  rw [unifAvg_mul_left, unifAvg_add]
  linarith

#check LawL.projection_limit
#print axioms LawL.projection_limit

/-- Use the square of the projection as-is unless mass one is required. -/
def criticalDensity (conv : Convention) (w b : I → ℝ) (z : ℝ) : Cube I → ℝ :=
  let g := projectedDensity w b z
  match conv with
  | .unconstrained | .nonneg => g
  | .massOne | .prob => fun x => (unifAvg g)⁻¹ * g x

private lemma tail_compl_pos (z : ℝ) : 0 < 1 - stdGaussianCDF (-z) := by
  rw [← gaussian_tail, ← probReal_univ (μ := gaussianReal 0 1), ← measureReal_compl measurableSet_Ioi,
    Set.compl_Ioi, Measure.real_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  rw [Real.volume_Iic] at hv
  exact ENNReal.top_ne_zero hv

private lemma event_distance {f g : Cube I → ℝ} (hf : unifAvg f = 1) (hg : unifAvg g = 1)
    (p : Cube I → ℝ) (hp : ∀ x, p x = 0 ∨ p x = 1) :
    2 * (unifAvg (fun x => g x * p x) - unifAvg (fun x => f x * p x)) ≤
      unifAvg (fun x => |f x - g x|) := by
  have he (x : Cube I) : 2 * (g x * p x - f x * p x) + (f x - g x) ≤ |f x - g x| := by
    rcases hp x with h|h <;> rw [h] <;> linarith [le_abs_self (f x - g x), neg_abs_le (f x - g x)]
  have h := unifAvg_mono he
  rw [unifAvg_add, unifAvg_mul_left, unifAvg_sub, unifAvg_sub, hf, hg, sub_self, add_zero] at h
  exact h

/-- Unconditional convergence for the *constructed densities*. Their error,
not just a bound on it, has the claimed limit for every convention. -/
theorem LawL.criticalDensity_limit {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (conv : Convention) (z : ℝ) :
    (∀ᶠ n in atTop, Feasible conv (w n) (totalS (w n) (b n) + z * totalT (w n) (b n))
      (criticalDensity conv (w n) (b n) z)) ∧
    Tendsto (fun n => unifAvg (fun x => |criticalDensity conv (w n) (b n) z x - prodDensity (b n) x|))
      atTop (𝓝 (limitFactor conv * stdGaussianCDF (-z))) := by
  let g := fun n => projectedDensity (w n) (b n) z
  let f := fun n x => (unifAvg (g n))⁻¹ * g n x
  let p := fun n x => if z < physical (w n) (b n) x then (1:ℝ) else 0
  have hmass (n : ℕ) : unifAvg (g n) = 1 - lostMass (w n) (b n) z :=
    projectedDensity_mass _ _ (hb n) z
  have hpos := h.budget_nonneg hw hb hT z
  constructor
  · filter_upwards [hpos] with n hd
    have hn : Feasible .nonneg (w n) (totalS (w n) (b n) + z * totalT (w n) (b n)) (g n) :=
      ⟨projectedDensity_degree (hw n) (hT n) z, fun _ => sq_nonneg _⟩
    have hp := (projectedDensity_normalized (hw n) (hb n) (hT n) hd).1
    cases conv with
    | unconstrained => exact feasible_unconstrained_of hn
    | nonneg => exact hn
    | massOne => exact feasible_of_prob hp
    | prob => exact hp
  have hl := h.lostMass_limit hw hb hT z
  have hu := hl.add ((h.projection_overshoot hw hb hT z).sqrt.const_mul 4)
  rw [Real.sqrt_zero, mul_zero, add_zero] at hu
  have hg : Tendsto (fun n => unifAvg (fun x => |g n x - prodDensity (b n) x|)) atTop
      (𝓝 (stdGaussianCDF (-z))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_
      (fun n => projectedDensity_error _ _ (hb n) z)
    intro n
    have hh := unifAvg_mono (fun x => show prodDensity (b n) x - g n x ≤
      |g n x - prodDensity (b n) x| by rw [abs_sub_comm]; exact le_abs_self _)
    rw [unifAvg_sub, unifAvg_prodDensity, hmass] at hh
    linarith
  have hm : Tendsto (fun n => unifAvg (g n)) atTop (𝓝 (1 - stdGaussianCDF (-z))) :=
    (hl.const_sub 1).congr fun n => (hmass n).symm
  have he : Tendsto (fun n => unifAvg (fun x => g n x * p n x)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.projection_limit hw hb hT z) ?_ ?_
    · exact fun n => unifAvg_nonneg fun x => mul_nonneg (sq_nonneg _)
        (by unfold p; split <;> norm_num)
    · intro n
      refine unifAvg_mono fun x => ?_
      unfold g p projectedDensity cut
      split
      · simp
      · rw [mul_zero]; exact sq_nonneg _
  have he' : Tendsto (fun n => unifAvg (fun x => f n x * p n x)) atTop (𝓝 0) := by
    have hh := (hm.inv₀ (tail_compl_pos z).ne').mul he
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    simp only [f, mul_assoc, unifAvg_mul_left]
  have hf : Tendsto (fun n => unifAvg (fun x => |f n x - prodDensity (b n) x|)) atTop
      (𝓝 (2 * stdGaussianCDF (-z))) := by
    have hh := ((h.physical_tail hw hb hT z).sub he').const_mul 2
    rw [sub_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh (hg.const_mul 2) ?_ ?_
    · filter_upwards [hpos] with n hd
      exact event_distance (f := f n) (projectedDensity_normalized (hw n) (hb n) (hT n) hd).1.2.2
        (unifAvg_prodDensity _) (p n) (fun x => by unfold p; split <;> simp)
    · filter_upwards [hpos] with n hd
      exact (projectedDensity_normalized (hw n) (hb n) (hT n) hd).2
  cases conv with
  | unconstrained | nonneg => rw [limitFactor, one_mul]; exact hg
  | massOne | prob => exact hf

#check LawL.criticalDensity_limit
#print axioms LawL.criticalDensity_limit

/-- A parity-multiplied nonnegative-frequency filter. `c` may include
Blaschke coefficients and averaged translations; `f` acts on the centered
frequency, not on an unweighted count of the coordinates. -/
def parityFilter (w b : I → ℝ) (K : Finset (I → ℕ)) (c : (I → ℕ) → ℝ) (f : ℝ → ℝ)
    (x : Cube I) : ℝ :=
  ∑ k ∈ K, c k * f (((∑ i, (k i : ℝ) * w i) - totalR w b) / totalT w b) *
    ∏ i, bit i x ^ (k i + 1)

/-- A strict cutoff in frequency kills every forbidden coefficient, including
a tie at exactly `S+zT`. Translations can change the coefficients arbitrarily. -/
lemma parityFilter_support {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < totalT w b)
    (K : Finset (I → ℕ)) (c : (I → ℕ) → ℝ) {f : ℝ → ℝ} {z : ℝ}
    (hf : ∀ y, -z ≤ y → f y = 0) (J : Finset I)
    (hJ : ∑ i ∈ J, w i ≤ totalS w b + z * totalT w b) :
    walshCoeff (parityFilter w b K c f) J = 0 := by
  unfold walshCoeff parityFilter
  simp only [sum_mul, unifAvg_sum]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : -z ≤ ((∑ i, (k i : ℝ) * w i) - totalR w b) / totalT w b
  · simp only [hf _ hk, mul_zero, zero_mul, unifAvg_const]
  have he : ∃ i ∉ J, k i = 0 := by
    by_contra! hn
    have hc : ∑ i ∈ Jᶜ, w i ≤ ∑ i, (k i : ℝ) * w i := by
      refine le_trans (b := ∑ i ∈ Jᶜ, (k i : ℝ) * w i) (sum_le_sum fun i hi => ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (by positivity) (hw i).le)
      have hki : 1 ≤ (k i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hn i (mem_compl.mp hi))
      exact le_mul_of_one_le_left (hw i).le hki
    have hW : ∑ i ∈ Jᶜ, w i + ∑ i ∈ J, w i = totalW w := sum_compl_add_sum J w
    unfold totalS at hJ
    exact hk ((le_div_iff₀ hT).mpr (by linarith))
  obtain ⟨i,hi,hki⟩ := he
  let g := fun j σ => sgn σ ^ (k j + 1) * (if j ∈ J then sgn σ else 1)
  have heq (x : Cube I) : (∏ j, bit j x ^ (k j+1)) * walsh J x = ∏ j, g j (x j) := by
    unfold g walsh bit
    rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [mul_assoc, heq]
  rw [unifAvg_mul_left, unifAvg_mul_left, unifAvg_prod_factor_real g, prod_eq_zero (mem_univ i),
    mul_zero, mul_zero]
  simp [g, hi, hki, sgn]

/-- The factor two for mass one uses the centered test `2ψ-1`.
No sign condition on the approximant is used. -/
theorem approxError_ge_high_test {w b : I → ℝ} {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    {ψ : Cube I → ℝ} (hr : ∀ x, -η ≤ ψ x ∧ ψ x ≤ 1+η)
    (hs : ∀ J : Finset I, ∑ i ∈ J, w i ≤ d → walshCoeff ψ J = 0)
    (conv : Convention) :
    limitFactor conv * unifAvg (fun x => prodDensity b x * ψ x) / (1+2*η) ≤
      approxError conv w b d := by
  have hne : {e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|)}.Nonempty :=
    ⟨_, fun _ => 1, feasible_of_prob
      ⟨hasWeightedDeg_const hd 1, fun _ => zero_le_one, unifAvg_const 1⟩, rfl⟩
  refine le_csInf hne ?_
  rintro e ⟨f,hf,rfl⟩
  have ho : unifAvg (fun x => f x * ψ x) = 0 := by
    rw [walsh_parseval]
    refine sum_eq_zero fun J _ => ?_
    rcases le_or_gt (∑ i ∈ J, w i) d with h|h
    · rw [hs J h, mul_zero]
    · rw [hf.1 J h, zero_mul]
  let a := limitFactor conv
  have hc : (a-1) * (1 - unifAvg f) = 0 := by
    cases conv with
    | unconstrained | nonneg => simp [a, limitFactor]
    | massOne => rw [show unifAvg f = 1 from hf.2]; ring
    | prob => rw [show unifAvg f = 1 from hf.2.2]; ring
  have ht (x : Cube I) : |a * ψ x - (a-1)| ≤ 1+2*η := by
    obtain ⟨h1,h2⟩ := hr x
    unfold a
    cases conv <;> simp only [limitFactor] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : a * unifAvg (fun x => prodDensity b x * ψ x) =
      unifAvg (fun x => (prodDensity b x - f x) * (a * ψ x - (a-1))) := by
    have he' (x : Cube I) : (prodDensity b x - f x) * (a * ψ x - (a-1)) =
        a * (prodDensity b x * ψ x - f x * ψ x) - (a-1) * (prodDensity b x - f x) := by ring
    simp_rw [he']
    rw [unifAvg_sub, unifAvg_mul_left, unifAvg_mul_left, unifAvg_sub, unifAvg_sub,
      unifAvg_prodDensity, ho, hc, sub_zero, sub_zero]
  rw [div_le_iff₀ (by positivity : 0 < 1+2*η), he, mul_comm, ← unifAvg_mul_left]
  refine unifAvg_mono fun x => (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (ht x) (abs_nonneg _)

/-- Remaining uniform-filter problem stated purely on the finite cubes.
The two estimates required here are range on *every* string and approximation
of the physical tail in biased L¹. Neither a spectral gap nor an approximation
error bound is assumed. -/
def HasTailFilters {A : ℕ → Type} [∀ n, Fintype (A n)] (w b : ∀ n, A n → ℝ) (z : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    ∃ (K : Finset (A n → ℕ)) (c : (A n → ℕ) → ℝ) (f : ℝ → ℝ),
      (∀ y, -z ≤ y → f y = 0) ∧
      let ψ := parityFilter (w n) (b n) K c f
      (∀ x, -η ≤ ψ x ∧ ψ x ≤ 1+η) ∧
      unifAvg (fun x => prodDensity (b n) x *
        |ψ x - (if z < physical (w n) (b n) x then 1 else 0)|) ≤ η

/-- Reduction of the forward limit to the uniform filter construction.
The critical cost, all four constraint sets and both Gaussian constants are
the same as in `converse_under_infinitesimality`. -/
theorem LawL.forward_of_tail_filters {A : ℕ → Type} [∀ n, Fintype (A n)] {w b : ∀ n, A n → ℝ}
    (h : LawL w b) (hw : ∀ n i, 0 < w n i) (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n)) (conv : Convention) (z : ℝ)
    (hf : HasTailFilters w b z) :
    Tendsto (fun n => approxError conv (w n) (b n)
      (totalS (w n) (b n) + z * totalT (w n) (b n))) atTop
      (𝓝 (limitFactor conv * stdGaussianCDF (-z))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => h.forward_upper hw hb hT conv z hr⟩
  let a := limitFactor conv
  have ha : 0 < a := by unfold a; cases conv <;> simp [limitFactor]
  have ht : Tendsto (fun η : ℝ => a * (stdGaussianCDF (-z) - η) / (1+2*η)) (𝓝[>] 0)
      (𝓝 (a * stdGaussianCDF (-z))) := by
    have hi : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Pi.div_def] using ((hi.const_sub (stdGaussianCDF (-z))).const_mul a).div
      ((hi.const_mul 2).const_add 1) (by norm_num)
  obtain ⟨η,hrη,hη⟩ := ((ht.eventually (lt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  change 0 < η at hη
  have hlim := (((h.physical_tail hw hb hT z).sub_const η).const_mul a).div_const (1+2*η)
  filter_upwards [h.budget_nonneg hw hb hT z, hf η hη, hlim.eventually (lt_mem_nhds hrη)]
    with n hd hn hn'
  obtain ⟨K,c,f,hf',hr',he⟩ := hn
  let ψ := parityFilter (w n) (b n) K c f
  let u := fun x => if z < physical (w n) (b n) x then (1:ℝ) else 0
  have hl : unifAvg (fun x => prodDensity (b n) x * u x) - η ≤
      unifAvg (fun x => prodDensity (b n) x * ψ x) := by
    rw [sub_le_comm, ← unifAvg_sub]
    refine (unifAvg_mono fun x => ?_).trans he
    rw [← mul_sub, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (prodDensity_nonneg (hb n) x)
  have hh := approxError_ge_high_test (b := b n) hd hη.le hr'
    (parityFilter_support (hw n) (hT n) K c hf') conv
  exact hn'.trans_le ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl ha.le) (by positivity)).trans hh)

#print HasTailFilters
#check parityFilter_support
#print axioms parityFilter_support
#check approxError_ge_high_test
#print axioms approxError_ge_high_test
#check LawL.forward_of_tail_filters
#print axioms LawL.forward_of_tail_filters

end PartialComposition.ProductLaw
