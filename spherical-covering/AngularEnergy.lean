module

public import AngularLoss
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp

/-!
# The orthant deformation energy

The measure is Lebesgue measure on the closed positive orthant, tilted by the
quadratic potential of the Gram matrix. No lower spectral bound for G is
needed: the signed inequality gives a Gaussian envelope on this orthant.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Operator (ι : Type*) := (ι → ℝ) →ₗ[ℝ] (ι → ℝ)

def orthant (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  volume.restrict (Set.Ici 0)

def weight (G : (ι → ℝ) → (ι → ℝ)) (K : ℝ) (w : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, w i * G w i) / (2 * K))

def deformationSq (D : Operator ι) (w : ι → ℝ) : ℝ := ∑ i, (D w i) ^ 2

def mass (G : (ι → ℝ) → (ι → ℝ)) (K : ℝ) : ℝ :=
  ∫ w, weight G K w ∂orthant ι

def energy (G : (ι → ℝ) → (ι → ℝ)) (K : ℝ) (D : Operator ι) : ℝ :=
  (∫ w, deformationSq D w * weight G K w ∂orthant ι) / mass G K

variable {G : (ι → ℝ) → (ι → ℝ)} {K : ℝ} {D : Operator ι}

theorem weight_continuous (hG : Continuous G) (K : ℝ) : Continuous (weight G K) := by
  exact ((continuous_finsetSum univ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp hG)).neg.div_const _).rexp

theorem deformationSq_continuous (D : Operator ι) : Continuous (deformationSq D) :=
  continuous_finsetSum univ fun i _ =>
    ((continuous_apply i).comp D.continuous_of_finiteDimensional).pow 2

theorem deformationSq_nonneg (D : Operator ι) (w : ι → ℝ) : 0 ≤ deformationSq D w :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem gaussian_envelope {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ι → ℝ => Real.exp (-c * ∑ i, w i ^ 2)) (orthant ι) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun _ : ι => fun x : ℝ => Real.exp (-c * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hc)
  simp only [Finset.mul_sum, Real.exp_sum, orthant, volume_pi]
  exact h.integrableOn

/-- The key use of (M) for existence of the measure. The regularity
assumption D ≠ 0 is not needed for this estimate. -/
theorem orthant_exponent (hM : Signed G K) (hK : 0 < K) (hn : 0 < (Fintype.card ι : ℝ))
    {w : ι → ℝ} (hw : 0 ≤ w) :
    -(∑ i, w i * G w i) / (2*K) ≤ -2 * (1 / (4 * Fintype.card ι)) * (∑ i, w i ^ 2) := by
  have hs := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := w) (fun i _ => hw i)
  have h := (mul_le_mul_of_nonneg_left hs hK.le).trans (hM w)
  field_simp
  linarith only [h]

private theorem deformationSq_bound (D : Operator ι) (w : ι → ℝ) :
    deformationSq D w ≤ Fintype.card ι * ‖LinearMap.toContinuousLinearMap D‖ ^ 2 *
      (∑ i, w i ^ 2) := by
  have hw : ‖w‖ ^ 2 ≤ ∑ i, w i ^ 2 := by
    have h0 := sum_nonneg (s := univ) fun i _ => sq_nonneg (w i)
    rw [← Real.sq_sqrt h0]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i)
  have hD : ‖D w‖ ≤ ‖LinearMap.toContinuousLinearMap D‖ * ‖w‖ :=
    (LinearMap.toContinuousLinearMap D).le_opNorm w
  calc
    deformationSq D w ≤ ∑ _i : ι, ‖D w‖ ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (D w) i) 2
      rwa [Real.norm_eq_abs, sq_abs] at hi
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

private theorem absorb_quadratic {t c : ℝ} (hc : 0 < c) :
    t * Real.exp (-2 * c * t) ≤ c⁻¹ * Real.exp (-c * t) := by
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  calc
    c * t * Real.exp (-2 * c * t) ≤ Real.exp (c*t) * Real.exp (-2 * c * t) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (c*t)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Both zeroth and second moments exist, including for a singular G
satisfying (M). -/
theorem orthant_integrable (hM : Signed G K) (hG : Continuous G) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (D : Operator ι) :
    Integrable (weight G K) (orthant ι) ∧
    Integrable (fun w => deformationSq D w * weight G K w) (orthant ι) := by
  let c := 1 / (4 * (Fintype.card ι : ℝ))
  let A := (Fintype.card ι : ℝ) * ‖LinearMap.toContinuousLinearMap D‖ ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hw : ∀ᵐ w ∂orthant ι, weight G K w ≤ Real.exp (-2 * c * ∑ i, w i ^ 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : ι → ℝ)))] with w hw
    exact Real.exp_le_exp.mpr (orthant_exponent hM hK hn hw)
  constructor
  · refine (gaussian_envelope (ι := ι) (show 0 < 2*c by positivity)).mono'
      (weight_continuous hG K).aestronglyMeasurable ?_
    filter_upwards [hw] with w he
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < weight G K w from Real.exp_pos _), neg_mul_eq_neg_mul]
    exact he
  · refine ((gaussian_envelope (ι := ι) hc).const_mul (A*c⁻¹)).mono'
      ((deformationSq_continuous D).mul (weight_continuous hG K)).aestronglyMeasurable ?_
    filter_upwards [hw] with w he
    have hw₀ : 0 ≤ weight G K w := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (deformationSq_nonneg D w) hw₀)]
    refine (mul_le_mul (deformationSq_bound D w) he hw₀
      (mul_nonneg hA (sum_nonneg fun i _ => sq_nonneg _))).trans ?_
    change A * (∑ i, w i ^ 2) * _ ≤ _
    rw [mul_assoc A, mul_assoc A c⁻¹]
    exact mul_le_mul_of_nonneg_left (absorb_quadratic hc) hA

private theorem orthant_integral_pos {f : (ι → ℝ) → ℝ} (hc : Continuous f)
    (hi : Integrable f (orthant ι)) (hf : ∀ w, 0 ≤ f w)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hp : 0 < f w) :
    0 < ∫ y, f y ∂orthant ι := by
  rw [integral_pos_iff_support_of_nonneg hf hi]
  let U := (⋂ i, {y : ι → ℝ | 0 < y i}) ∩ {y | 0 < f y}
  have hu : IsOpen U := (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_lt continuous_const hc)
  have hne : U.Nonempty := ⟨w, Set.mem_iInter.mpr hw, hp⟩
  refine (hu.measure_pos volume hne).trans_le ((measure_mono ?_).trans
    (Measure.le_restrict_apply (μ := volume) (Set.Ici 0) (Function.support f)))
  exact fun y hy => ⟨(show 0 < f y from hy.2).ne',
    fun i => (show 0 < y i from Set.mem_iInter.mp hy.1 i).le⟩

/-- A nonzero linear deformation cannot vanish on every strictly positive
vector: every vector is a difference of two such vectors. -/
theorem deformation_witness (hD : D ≠ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ 0 < deformationSq D w := by
  by_contra! h
  apply hD
  have hz (w : ι → ℝ) (hw : ∀ i, 0 < w i) : D w = 0 := by
    funext i
    have hi := (single_le_sum (f := fun j => (D w j)^2) (fun j _ => sq_nonneg _)
      (mem_univ i)).trans (h w hw)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  apply LinearMap.ext
  intro y
  let v := fun i => 1 + |y i|
  have hv : ∀ i, 0 < v i := fun i => by unfold v; positivity
  have hu : ∀ i, 0 < (y + v) i := fun i => by
    change 0 < y i + (1 + |y i|)
    linarith only [neg_le_abs (y i)]
  have h' := hz (y + v) hu
  rw [map_add, hz v hv, add_zero] at h'
  exact h'

theorem mass_pos (hM : Signed G K) (hG : Continuous G) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) : 0 < mass G K :=
  orthant_integral_pos (weight_continuous hG K) (orthant_integrable hM hG hK hn 0).1
    (fun _ => (Real.exp_pos _).le) (w := 1) (fun _ => zero_lt_one) (Real.exp_pos _)

/-- Strict positivity for nonregular matrices, with no positivity or
integrability hypotheses on the orthant law. -/
theorem energy_pos (hM : Signed G K) (hG : Continuous G) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (hD : D ≠ 0) : 0 < energy G K D := by
  obtain ⟨w, hw, hp⟩ := deformation_witness hD
  refine div_pos (orthant_integral_pos ((deformationSq_continuous D).mul (weight_continuous hG K))
    (orthant_integrable hM hG hK hn D).2 ?_ hw ?_) (mass_pos hM hG hK hn)
  · exact fun y => mul_nonneg (deformationSq_nonneg D y) (Real.exp_pos _).le
  · exact mul_pos hp (Real.exp_pos _)

/-- The closed angular certification rectangles, with the two low and two
bridge rectangles kept separate for the dimension-dependent estimates. -/
def Band.Covers (r : Band) (n K : ℝ) : Prop :=
  r.row.nMin ≤ n ∧ n ≤ r.row.nMax ∧
  match r with
  | .calibration | .initial => 6 ≤ K ∧ K ≤ 7
  | .low => (7 ≤ K ∧ K ≤ 9) ∨ (67 ≤ n ∧ 9 ≤ K ∧ K ≤ 12)
  | .high => 18 ≤ K ∧ K ≤ 24
  | .bridge => (12 ≤ K ∧ K ≤ 18) ∨ (251 ≤ n ∧ n ≤ 321 ∧ 24 ≤ K ∧ K ≤ 30)

def regularD (n K : ℝ) : ℝ := (n - K) / (n - 1)
def regularA (n K : ℝ) : ℝ := (K - 1) / (n - 1)

theorem Band.Covers.bounds {r : Band} {n : ℝ} (hr : r.Covers n K) :
    46 ≤ n ∧ 6 ≤ K ∧ K ≤ 30 ∧ 4/5 ≤ regularD n K ∧ regularD n K ≤ 1 ∧
    5 ≤ K * regularD n K ∧ regularD n K + n * regularA n K = K := by
  have h : 46 ≤ n ∧ 6 ≤ K ∧ K ≤ 30 ∧ 5 * K ≤ n + 4 := by
    cases r <;> norm_num [Band.Covers, Band.row] at hr <;>
      rcases hr with ⟨_, _, ht⟩ <;> cases ht <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hn, hk, hk', he⟩ := h
  have hden : 0 < n - 1 := by linarith
  have hd : 4/5 ≤ regularD n K := (le_div_iff₀ hden).mpr (by linarith)
  refine ⟨hn, hk, hk', hd, (div_le_iff₀ hden).mpr (by linarith), ?_, ?_⟩
  · by_cases h7 : 7 ≤ K
    · linarith only [mul_le_mul h7 hd (by norm_num) (by linarith)]
    · have hd' : 5/6 ≤ regularD n K := (le_div_iff₀ hden).mpr (by linarith)
      linarith only [mul_le_mul hk hd' (by norm_num) (by linarith)]
  · unfold regularD regularA
    field_simp
    ring

variable {d a : ℝ}

theorem gram_continuous (D : Operator ι) (d a : ℝ) : Continuous (gram D d a) := by
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp D.continuous_of_finiteDimensional).add
    (continuous_const.mul (continuous_apply i))).add
    (continuous_const.mul (continuous_finsetSum univ fun j _ => continuous_apply j))

theorem regular_signed (hd : 0 ≤ d) (hk : d + (Fintype.card ι : ℝ) * a = K) :
    Signed (gram (0 : Operator ι) d a) K := by
  intro w
  have he : (∑ i, w i * gram (0 : Operator ι) d a w i) =
      d * (∑ i, w i ^ 2) + (a * ∑ i, w i) * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [gram]; ring
  have hc : (∑ i, w i) ^ 2 ≤ (Fintype.card ι : ℝ) * (∑ i, w i ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) w
  rw [he, ← hk]
  linarith only [mul_le_mul_of_nonneg_left hc hd]

def density (G : (ι → ℝ) → (ι → ℝ)) (K : ℝ) (w : ι → ℝ) : ℝ :=
  weight G K w / mass G K

/-- Basic facts for normalized densities, used with the same deformation
operator under the given Gram and under the regular Gram. -/
structure Law (ρ : (ι → ℝ) → ℝ) (D : Operator ι) (E : ℝ) : Prop where
  cont : Continuous ρ
  pos : ∀ w, 0 < ρ w
  finite : Integrable ρ (orthant ι)
  prob : (∫ w, ρ w ∂orthant ι) = 1
  second : Integrable (fun w => deformationSq D w * ρ w) (orthant ι)
  value : (∫ w, deformationSq D w * ρ w ∂orthant ι) = E

theorem density_law (hM : Signed G K) (hG : Continuous G) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (D : Operator ι) :
    Law (density G K) D (energy G K D) := by
  have hm := mass_pos hM hG hK hn
  obtain ⟨h1, h2⟩ := orthant_integrable hM hG hK hn D
  refine ⟨(weight_continuous hG K).div_const _, fun w => div_pos (Real.exp_pos _) hm,
    h1.div_const _, ?_, ?_, ?_⟩
  · unfold density
    rw [integral_div]
    exact div_self hm.ne'
  · simp only [density, ← mul_div_assoc]
    exact h2.div_const _
  · simp only [density, ← mul_div_assoc, integral_div, energy]

variable {ρ τ : (ι → ℝ) → ℝ} {E E₀ : ℝ}

/-- The fourth-moment estimate required for log-concave marginals. -/
def Fourth (ρ : (ι → ℝ) → ℝ) (D : Operator ι) (E : ℝ) : Prop :=
  Integrable (fun w => deformationSq D w ^ 2 * ρ w) (orthant ι) ∧
  (∫ w, deformationSq D w ^ 2 * ρ w ∂orthant ι) ≤ 12 * E ^ 2

def hellingerSq (ρ τ : (ι → ℝ) → ℝ) : ℝ :=
  ∫ w, (Real.sqrt (ρ w) - Real.sqrt (τ w)) ^ 2 ∂orthant ι

theorem Law.nonneg (h : Law ρ D E) : 0 ≤ E := by
  rw [← h.value]
  exact integral_nonneg fun w => mul_nonneg (deformationSq_nonneg D w) (h.pos w).le

private theorem hellinger_finite (h : Law ρ D E) (h₀ : Law τ D E₀) :
    Integrable (fun w => (Real.sqrt (ρ w) - Real.sqrt (τ w)) ^ 2) (orthant ι) := by
  refine (h.finite.add h₀.finite).mono' ((h.cont.sqrt.sub h₀.cont.sqrt).pow 2).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  linarith only [Real.sq_sqrt (h.pos w).le, Real.sq_sqrt (h₀.pos w).le,
    mul_nonneg (Real.sqrt_nonneg (ρ w)) (Real.sqrt_nonneg (τ w))]

private theorem young_transfer (X t r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    2*t*(X*s - X*r) ≤ t^2 * (Real.sqrt r - Real.sqrt s)^2 + 2*(X^2*r + X^2*s) := by
  have aux (a b : ℝ) : 2*t*(X*b^2 - X*a^2) ≤ t^2*(a-b)^2 + 2*(X^2*a^2 + X^2*b^2) := by
    linarith only [sq_nonneg (t*(b-a) - X*(a+b)), sq_nonneg (X*(a-b))]
  simpa only [Real.sq_sqrt hr, Real.sq_sqrt hs] using aux (Real.sqrt r) (Real.sqrt s)

/-- Change of law for any Hellinger radius `z` and target energy ratio `b`.
The chosen Young parameter avoids division by either energy. -/
theorem energy_ratio (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hf : Fourth ρ D E) (hf₀ : Fourth τ D E₀) {z b : ℝ} (hz : 0 < z)
    (hdist : hellingerSq ρ τ ≤ z) (hb : 1 < b)
    (hbound : 24*z*(1+b^2) ≤ (b-1)^2) : E₀ ≤ b*E := by
  let t := (E₀-E)/z
  have hi := hellinger_finite h h₀
  have hf' : Integrable (fun w => deformationSq D w ^ 2 * ρ w + deformationSq D w ^ 2 * τ w)
      (orthant ι) := hf.1.add hf₀.1
  have hd' : Integrable (fun w => deformationSq D w * τ w - deformationSq D w * ρ w)
      (orthant ι) := h₀.second.sub h.second
  have hy : (∫ w, 2*t*(deformationSq D w * τ w - deformationSq D w * ρ w) ∂orthant ι) ≤
      ∫ w, t^2 * (Real.sqrt (ρ w) - Real.sqrt (τ w))^2 +
        2*(deformationSq D w ^ 2 * ρ w + deformationSq D w ^ 2 * τ w) ∂orthant ι :=
    integral_mono (hd'.const_mul (2*t)) ((hi.const_mul (t^2)).add (hf'.const_mul 2))
      fun w => young_transfer _ _ _ _ (h.pos w).le (h₀.pos w).le
  rw [integral_const_mul, integral_sub h₀.second h.second, h₀.value, h.value,
    integral_add (hi.const_mul _) (hf'.const_mul _), integral_const_mul, integral_const_mul,
    integral_add hf.1 hf₀.1] at hy
  have hdiff : (E₀-E)^2 ≤ 24*z*(E^2+E₀^2) := by
    have ht : 2*t*(E₀-E) ≤ t^2*z + 24*(E^2+E₀^2) := by
      unfold hellingerSq at hdist
      linarith only [hy,hf.2,hf₀.2,mul_le_mul_of_nonneg_left hdist (sq_nonneg t)]
    unfold t at ht
    field_simp at ht
    linarith only [ht]
  by_contra! hbad
  have hpos : 0 < E₀ := (mul_nonneg (by linarith) h.nonneg).trans_lt hbad
  have hgt : 0 < (E₀-b*E)*(b*E₀-E) := by
    exact mul_pos (sub_pos.mpr hbad) (sub_pos.mpr (((le_mul_of_one_le_left h.nonneg hb.le).trans_lt
      hbad).trans (lt_mul_of_one_lt_left hpos hb)))
  linarith only [hgt,mul_le_mul_of_nonneg_right hbound (add_nonneg (sq_nonneg E) (sq_nonneg E₀)),
    mul_le_mul_of_nonneg_right hdiff (show 0 ≤ 1+b^2 by positivity)]

theorem energy_transfer (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hf : Fourth ρ D E) (hf₀ : Fourth τ D E₀)
    (hsmall : E ≤ 1/25) (hkd : 5 ≤ K*d) (hlog : 2*K*d * hellingerSq ρ τ ≤ E) :
    E₀ ≤ 3 * E := by
  have hpos : 0 ≤ hellingerSq ρ τ := integral_nonneg fun _ => sq_nonneg _
  have hdist : hellingerSq ρ τ ≤ 1/250 := by
    linarith only [mul_le_mul_of_nonneg_right hkd hpos, hlog, hsmall]
  exact energy_ratio h h₀ hf hf₀ (by norm_num) hdist (by norm_num) (by norm_num)

private theorem Law.coordinate (h : Law τ D E₀) (i : ι) :
    Integrable (fun w => (D w i)^2 * τ w) (orthant ι) := by
  refine h.second.mono' ((((continuous_apply i).comp D.continuous_of_finiteDimensional).pow 2).mul
    h.cont).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (h.pos w).le)]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun j => (D w j)^2) (fun j _ => sq_nonneg _) (mem_univ i)) (h.pos w).le

/-- Jensen's inequality at the regular barycenter, with the first moment
stated before applying the deformation. -/
theorem energy_mean (h : Law τ D E₀) {m : ℝ}
    (hm : (∫ w, τ w • w ∂orthant ι) = m • (1 : ι → ℝ)) :
    m ^ 2 * (∑ i, (D 1 i)^2) ≤ E₀ := by
  have hw : Integrable (fun w => τ w • w) (orthant ι) ∨ m • (1 : ι → ℝ) = 0 := by
    by_cases hi : Integrable (fun w => τ w • w) (orthant ι)
    · exact Or.inl hi
    · exact Or.inr (hm.symm.trans (integral_undef hi))
  have hs := h.coordinate
  rw [← h.value]
  simp only [deformationSq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hs i)]
  apply sum_le_sum
  intro i _
  let L : (ι → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap D)
  have he : L (m • (1 : ι → ℝ)) = m * D 1 i := by rw [map_smul]; rfl
  rcases hw with hw | hw
  · have hi := L.integrable_comp hw
    have hv := L.integral_comp_comm hw
    rw [hm, he] at hv
    have hj : (∫ w, (2*(m * D 1 i)) * L (τ w • w) - (m * D 1 i)^2 * τ w ∂orthant ι) ≤
        ∫ w, (D w i)^2 * τ w ∂orthant ι := by
      apply integral_mono ((hi.const_mul _).sub (h.finite.const_mul _)) (hs i)
      intro w
      change 2 * (m * D 1 i) * L (τ w • w) - (m * D 1 i)^2 * τ w ≤ _
      rw [map_smul, smul_eq_mul]
      change 2 * (m * D 1 i) * (τ w * D w i) - (m * D 1 i)^2 * τ w ≤ _
      linarith only [mul_nonneg (sq_nonneg (D w i - m * D 1 i)) (h.pos w).le]
    rw [integral_sub (hi.const_mul _) (h.finite.const_mul _), integral_const_mul, integral_const_mul,
      hv, h.prob] at hj
    linarith only [hj]
  · rw [hw, map_zero] at he
    rw [← mul_pow, ← he, zero_pow (by decide)]
    exact integral_nonneg fun w => mul_nonneg (sq_nonneg _) (h.pos w).le

/-- The single external log-concave marginal comparison used for the second
moment: the absolute value of the difference of two independent copies has
second moment at most twice the square of its first moment. -/
def SymmetricMoment (ρ X : (ι → ℝ) → ℝ) : Prop :=
  (∫ x, (∫ y, (X x - X y)^2 * ρ y ∂orthant ι) * ρ x ∂orthant ι) ≤
    2 * (∫ x, (∫ y, |X x - X y| * ρ y ∂orthant ι) * ρ x ∂orthant ι)^2

private theorem two_copy {X : (ι → ℝ) → ℝ} (h : Law ρ D E)
    (hi : Integrable (fun w => X w * ρ w) (orthant ι))
    (hs : Integrable (fun w => (X w)^2 * ρ w) (orthant ι)) (hc : SymmetricMoment ρ X) :
    (∫ w, (X w)^2 * ρ w ∂orthant ι) ≤ 5 * (∫ w, |X w| * ρ w ∂orthant ι)^2 := by
  let m := ∫ w, X w * ρ w ∂orthant ι
  let s := ∫ w, (X w)^2 * ρ w ∂orthant ι
  let b := ∫ w, |X w| * ρ w ∂orthant ι
  have habs (w : ι → ℝ) : |X w * ρ w| = |X w| * ρ w := by
    rw [abs_mul, abs_of_pos (h.pos w)]
  have hia : Integrable (fun w => |X w| * ρ w) (orthant ι) := by
    simpa only [habs] using hi.abs
  have hmb : |m| ≤ b := by
    simpa only [habs] using
      (abs_integral_le_integral_abs (f := fun w => X w * ρ w) (μ := orthant ι))
  have hinner (x : ι → ℝ) : (∫ y, (X x - X y)^2 * ρ y ∂orthant ι) =
      X x ^ 2 - 2 * m * X x + s := by
    have he (y : ι → ℝ) : (X x - X y)^2 * ρ y =
        X x^2 * ρ y - 2 * X x * (X y * ρ y) + X y^2 * ρ y := by ring
    simp only [he]
    have hi' : Integrable (fun y => X x^2 * ρ y - 2 * X x * (X y * ρ y)) (orthant ι) :=
      (h.finite.const_mul _).sub (hi.const_mul _)
    rw [integral_add hi' hs, integral_sub (h.finite.const_mul _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, h.prob]
    unfold m s
    ring
  have heq : (∫ x, (∫ y, (X x - X y)^2 * ρ y ∂orthant ι) * ρ x ∂orthant ι) =
      2 * s - 2 * m^2 := by
    have he (x : ι → ℝ) : (X x^2 - 2 * m * X x + s) * ρ x =
        X x^2 * ρ x - 2 * m * (X x * ρ x) + s * ρ x := by ring
    simp only [hinner, he]
    have hi' : Integrable (fun x => X x^2 * ρ x - 2 * m * (X x * ρ x)) (orthant ι) :=
      hs.sub (hi.const_mul _)
    rw [integral_add hi' (h.finite.const_mul _), integral_sub hs (hi.const_mul _),
      integral_const_mul, integral_const_mul, h.prob]
    unfold m s
    ring
  have hfirst (x : ι → ℝ) : (∫ y, |X x - X y| * ρ y ∂orthant ι) ≤ |X x| + b := by
    have hu : Integrable (fun y => |X x| * ρ y + |X y| * ρ y) (orthant ι) :=
      (h.finite.const_mul _).add hia
    have hb := integral_mono_of_nonneg
      (f := fun y => |X x - X y| * ρ y)
      (Filter.Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (h.pos y).le)
      hu (Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub _ _) (h.pos y).le)
    rwa [integral_add (h.finite.const_mul _) hia, integral_const_mul, h.prob, mul_one] at hb
  let Z := fun x => (∫ y, |X x - X y| * ρ y ∂orthant ι) * ρ x
  have hz : 0 ≤ ∫ x, Z x ∂orthant ι := integral_nonneg fun x =>
    mul_nonneg (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (h.pos y).le) (h.pos x).le
  have hz' : (∫ x, Z x ∂orthant ι) ≤ 2 * b := by
    have hu : Integrable (fun x => |X x| * ρ x + b * ρ x) (orthant ι) :=
      hia.add (h.finite.const_mul _)
    have hb := integral_mono_of_nonneg (f := Z)
      (Filter.Eventually.of_forall fun x => mul_nonneg
        (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (h.pos y).le) (h.pos x).le)
      hu (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hfirst x) (h.pos x).le)
    rw [integral_add hia (h.finite.const_mul _), integral_const_mul, h.prob] at hb
    change (∫ x, Z x ∂orthant ι) ≤ b + b * 1 at hb
    linarith only [hb]
  unfold SymmetricMoment at hc
  rw [heq] at hc
  change 2 * s - 2 * m^2 ≤ 2 * (∫ x, Z x ∂orthant ι)^2 at hc
  have hm := pow_le_pow_left₀ (abs_nonneg _) hmb 2
  rw [sq_abs] at hm
  change s ≤ 5 * b^2
  linarith only [hm, hc, pow_le_pow_left₀ hz hz' 2]

/-- The factor five in the angular comparison, using the radial identity
for absolute first moments. -/
theorem angular_moment (h : Law ρ D E) {v : ι → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hv : ∀ i, (∫ w, |D w i| * ρ w ∂orthant ι) = σ * v i)
    (hc : ∀ i, SymmetricMoment ρ (fun w => D w i)) : E ≤ 5 * ∑ i, v i ^ 2 := by
  rw [← h.value]
  simp only [deformationSq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h.coordinate i)]
  refine sum_le_sum fun i _ => ?_
  have hi : Integrable (fun w => D w i * ρ w) (orthant ι) := by
    refine ((h.coordinate i).add h.finite).mono' ((((continuous_apply i).comp
      D.continuous_of_finiteDimensional).mul h.cont).aestronglyMeasurable) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos w), Pi.add_apply]
    have ha : |D w i| ≤ (D w i)^2 + 1 := by
      linarith only [sq_nonneg (|D w i| - 1/2), sq_abs (D w i)]
    linarith only [mul_le_mul_of_nonneg_right ha (h.pos w).le]
  refine (two_copy h hi (h.coordinate i) (hc i)).trans ?_
  rw [hv, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ hσ' 2) (sq_nonneg (v i))]

private theorem log_majorant {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ x * Real.log (x/y) - x + y := by
  have rx := Real.sqrt_pos_of_pos hx
  have ry := Real.sqrt_pos_of_pos hy
  have hl := Real.log_le_sub_one_of_pos (div_pos ry rx)
  rw [Real.log_div ry.ne' rx.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le] at hl
  have he : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    rw [← mul_div_assoc, div_eq_iff rx.ne']
    linarith only [congrArg (fun t : ℝ => t * Real.sqrt y) (Real.sq_sqrt hx.le)]
  rw [Real.log_div hx.ne' hy.ne']
  linarith only [mul_le_mul_of_nonneg_left hl hx.le, he, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

/-- Forward relative entropy estimate; the log-Sobolev inequality supplying
the bound is an analytic premise, separate from the change of law. -/
def ForwardEntropy (ρ τ : (ι → ℝ) → ℝ) (K d E : ℝ) : Prop :=
  Integrable (fun w => ρ w * Real.log (ρ w / τ w)) (orthant ι) ∧
  2*K*d * (∫ w, ρ w * Real.log (ρ w / τ w) ∂orthant ι) ≤ E

theorem hellinger_le (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hkd : 0 ≤ K*d) (hf : ForwardEntropy ρ τ K d E) :
    2*K*d * hellingerSq ρ τ ≤ E := by
  have hi : Integrable (fun w => ρ w * Real.log (ρ w / τ w) - ρ w) (orthant ι) :=
    hf.1.sub h.finite
  have hlog : hellingerSq ρ τ ≤ ∫ w, ρ w * Real.log (ρ w / τ w) - ρ w + τ w ∂orthant ι :=
    integral_mono (hellinger_finite h h₀) (hi.add h₀.finite)
      fun w => log_majorant (h.pos w) (h₀.pos w)
  rw [integral_add hi h₀.finite, integral_sub hf.1 h.finite, h.prob, h₀.prob, sub_add_cancel] at hlog
  exact (mul_le_mul_of_nonneg_left hlog (by linarith only [hkd])).trans hf.2

private theorem tilted_minorant {x y u v t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) :
    t * (u*y + v*(y*Real.log (x/y)) - u*x) ≤
      t^2 * (Real.sqrt x - Real.sqrt y)^2 + (u-v)^2*y := by
  have hl := log_majorant hy hx
  rw [← inv_div x y, Real.log_inv] at hl
  have h := mul_le_mul_of_nonneg_left hl (mul_nonneg ht.le hv)
  have hc := sq_nonneg (t*(Real.sqrt x-Real.sqrt y) + (u-v)*Real.sqrt y)
  have hp := mul_nonneg (mul_nonneg ht.le hu) (sq_nonneg (Real.sqrt x-Real.sqrt y))
  have e : 0 ≤ (t*(Real.sqrt x-Real.sqrt y) + (u-v)*Real.sqrt y)^2 +
      t*u*(Real.sqrt x-Real.sqrt y)^2 +
      t*v*(y*(-Real.log (x/y))-y+x) - t*v*(Real.sqrt y-Real.sqrt x)^2 := by
    linarith only [h, hc, hp]
  ring_nf at e ⊢
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at e ⊢
  linarith only [e]

/-- The square-root change of measure only needs the regular-law second
moment of `U - V`. No variance or regularity hypothesis on the log ratio. -/
theorem tilted_transfer (h : Law ρ D E) (h₀ : Law τ D E₀)
    {U V : (ι → ℝ) → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ∀ᵐ w ∂orthant ι, 0 ≤ U w) (hv : ∀ᵐ w ∂orthant ι, 0 ≤ V w)
    (hi : Integrable (fun w => U w * ρ w) (orthant ι))
    (hi₀ : Integrable (fun w => U w * τ w) (orthant ι))
    (hl : Integrable (fun w => V w * (τ w * Real.log (ρ w / τ w))) (orthant ι))
    (hr : Integrable (fun w => (U w - V w)^2 * τ w) (orthant ι)) :
    t * ((∫ w, U w * τ w ∂orthant ι) +
      (∫ w, V w * (τ w * Real.log (ρ w / τ w)) ∂orthant ι) -
      (∫ w, U w * ρ w ∂orthant ι)) ≤
      t^2 * hellingerSq ρ τ + ∫ w, (U w - V w)^2 * τ w ∂orthant ι := by
  have hf := hellinger_finite h h₀
  have ha : Integrable (fun w => U w * τ w + V w * (τ w * Real.log (ρ w / τ w)))
      (orthant ι) := hi₀.add hl
  rw [← integral_add hi₀ hl, ← integral_sub ha hi, ← integral_const_mul, hellingerSq,
    ← integral_const_mul, ← integral_add (hf.const_mul _) hr]
  apply integral_mono_ae ((ha.sub hi).const_mul _) ((hf.const_mul _).add hr)
  filter_upwards [hu, hv] with w hu' hv'
  exact tilted_minorant (h.pos w) (h₀.pos w) hu' hv' ht

/-- The `L_D` change-of-law error in the angular comparison. -/
theorem angular_transfer (h : Law ρ D E) (h₀ : Law τ D E₀)
    {U V : (ι → ℝ) → ℝ} {n : ℝ} (hn : 0 < n) (hkd : 0 < K*d)
    (hu : ∀ᵐ w ∂orthant ι, 0 ≤ U w) (hv : ∀ᵐ w ∂orthant ι, 0 ≤ V w)
    (hi : Integrable (fun w => U w * ρ w) (orthant ι))
    (hi₀ : Integrable (fun w => U w * τ w) (orthant ι))
    (hl : Integrable (fun w => V w * (τ w * Real.log (ρ w / τ w))) (orthant ι))
    (hr : Integrable (fun w => (U w - V w)^2 * τ w) (orthant ι))
    (harg : (∫ w, (U w - V w)^2 * τ w ∂orthant ι) ≤ 4*n*eps^2*E)
    (hlog : 2*K*d * hellingerSq ρ τ ≤ E) :
    (∫ w, U w * τ w ∂orthant ι) +
      (∫ w, V w * (τ w * Real.log (ρ w / τ w)) ∂orthant ι) -
      (4 * Real.sqrt n / Real.sqrt (K*d)) * eps * E ≤ ∫ w, U w * ρ w ∂orthant ι := by
  let t := 2*Real.sqrt n*eps*Real.sqrt (K*d)
  have he : 0 < eps := by norm_num [eps]
  have ht : 0 < t := by unfold t; positivity
  have hp := tilted_transfer h h₀ ht hu hv hi hi₀ hl hr
  have hdist : K*d * hellingerSq ρ τ ≤ E := by linarith only [hlog, h.nonneg]
  have heq : t^2 = 4*n*eps^2*(K*d) := by
    simp only [t, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hkd.le]
    ring
  have htq : t * (4 * Real.sqrt n / Real.sqrt (K*d)) * eps * E = 8*n*eps^2*E := by
    have hs := Real.sqrt_pos_of_pos hkd
    calc
      _ = 8 * Real.sqrt n ^ 2 * eps^2 * E := by unfold t; field_simp; ring
      _ = _ := by rw [Real.sq_sqrt hn.le]
  rw [heq] at hp
  apply le_of_mul_le_mul_left _ ht
  linarith only [hp, harg, htq, mul_le_mul_of_nonneg_left hdist
    (show 0 ≤ 4*n*eps^2 by positivity)]

variable {r : Band} {ℓ β u σ S₀ : ℝ} {b₀ x₀ fStar p₀ : ι → ℝ}

/-- Small-deformation row control. The regular first moment is supplied as
a radial identity; its lower bound is obtained here from the tangents. -/
theorem row_control (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hf : Fourth ρ D E) (hf₀ : Fourth τ D E₀) (hlog : ForwardEntropy ρ τ K d E)
    (hkd : 5 ≤ K*d) (hsmall : E ≤ 1/25)
    (hn : 46 ≤ (Fintype.card ι : ℝ))
    (c₀ : Centroid (gram (0 : Operator ι) d a) K ℓ β u σ b₀ x₀ fStar p₀)
    (hu : u ≤ 1/5) (hfStar : ∑ i, fStar i ≤ 41/100)
    (hs : (Fintype.card ι : ℝ) * S₀ = ∑ i, b₀ i)
    (hm : (∫ w, τ w • w ∂orthant ι) = (σ * S₀) • (1 : ι → ℝ)) :
    (∑ i, (D 1 i)^2) ≤ 9 * E := by
  have hmean := tangent_mean c₀ hfStar (by norm_num) hs
  have hβ := mul_le_mul hn c₀.beta (by norm_num) (by linarith)
  have hS : 9/10 ≤ S₀ := by
    by_contra! hbad
    have hd : 3/100 ≤ ℓ - S₀ := by linarith [c₀.root]
    linarith only [hmean, hu, mul_le_mul hβ hd (by norm_num) (by linarith only [hβ])]
  have hb : 2/3 ≤ σ * S₀ := by
    linarith only [mul_le_mul c₀.radial hS (by norm_num) (by linarith [c₀.radial])]
  have hs' := pow_le_pow_left₀ (by norm_num) hb 2
  have hrow := energy_mean h₀ hm
  have hchange := energy_transfer h h₀ hf hf₀ hsmall hkd (hellinger_le h h₀ (by linarith) hlog)
  linarith only [hchange, hrow, h.nonneg, mul_le_mul_of_nonneg_right hs'
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (D 1 i))]

/-- The angular strict comparison with actual normalized orthant integrals.
Nonregularity replaces a free `q > 0` hypothesis. Both scalar coefficients
of the reference matrix are fixed by the band parameters. In particular no
energy, row bound or sign assumption on a deformation is needed.

The remaining inputs are the angular identities and tangent tests, scalar
cone and support certificates, intrinsic log-concave moment and entropy
bounds, and the raw transport estimates in `Transport`. -/
theorem strict_price_of_nonregular
    (hr : r.Covers (Fintype.card ι) K)
    (hd : d = regularD (Fintype.card ι) K) (ha : a = regularA (Fintype.card ι) K)
    (hM : Signed (gram D d a) K) (hne : gram D d a ≠ gram 0 d a)
    {b x f p P v j j₀ ξ : ι → ℝ} {F f₀ S slope shift B L η : ℝ}
    (c : Centroid (gram D d a) K ℓ β u σ b x f p)
    (c₀ : Centroid (gram (0 : Operator ι) d a) K ℓ β u σ b₀ x₀ fStar p₀)
    (hu : u ≤ 1/5) (hσ : σ ≤ 1)
    (hf₀ : (Fintype.card ι : ℝ) * (1 - f₀) ≤ r.row.center) (hF : |F - 1| ≤ eps)
    (hfStar : ∑ i, fStar i = Fintype.card ι * (F - f₀))
    (hs₀ : (Fintype.card ι : ℝ) * S₀ = ∑ i, b₀ i)
    (hm : (∫ w, density (gram (0 : Operator ι) d a) K w • w ∂orthant ι) =
      (σ * S₀) • (1 : ι → ℝ))
    (hs : (Fintype.card ι : ℝ) * S = ∑ i, b i) (hslope : 0 ≤ slope)
    (hcost : slope * u ≤ r.row.slopeCost) (hsupport : r.row.intercept + slope * (S - ℓ) ≤ B)
    (hshift : |shift| ≤ eps) (cones : ConeMeans r p P v j)
    (hv : ∀ i, (∫ w, |D w i| * density (gram D d a) K w ∂orthant ι) = σ * v i)
    (hc : ∀ i, SymmetricMoment (density (gram D d a) K) (fun w => D w i))
    (hfour : Fourth (density (gram D d a) K) D (energy (gram D d a) K D))
    (hfour₀ : Fourth (density (gram (0 : Operator ι) d a) K) D (energy (gram 0 d a) K D))
    (hlog : ForwardEntropy (density (gram D d a) K) (density (gram 0 d a) K) K d
      (energy (gram D d a) K D))
    (hid : ∀ i, ξ i - (B + shift) + theta * D ξ i = j i + j₀ i)
    (ht : Transport (Fintype.card ι) K d σ (Real.sqrt (energy (gram D d a) K D))
      (∑ i, D 1 i) L (∑ i, j₀ i ^ 2) η)
    (hprice : (∑ i, f i) - Fintype.card ι * (F - f₀) = (∑ i, P i) + L + ∑ i, D ξ i) :
    (Fintype.card ι : ℝ) * (F - f₀) < ∑ i, f i := by
  have hbounds := hr.bounds
  rw [← hd, ← ha] at hbounds
  obtain ⟨hn, hK, hK', hd₁, hd₂, hkd, hk⟩ := hbounds
  have hD : D ≠ 0 := fun h => hne (by rw [h])
  have hn₀ : 0 < (Fintype.card ι : ℝ) := by linarith
  have hk₀ : 0 < K := by linarith
  have hG := gram_continuous D d a
  have hq := energy_pos hM hG hk₀ hn₀ hD
  have hh := density_law hM hG hk₀ hn₀ D
  have hh₀ := density_law (regular_signed (by linarith only [hd₁]) hk)
    (gram_continuous 0 d a) hk₀ hn₀ D
  refine strict_price hM hd₁ hd₂ hK' hkd hk hr.1 hr.2.1 c hf₀ hF hs hslope hcost hsupport
    hshift cones (Real.sqrt_pos_of_pos hq) ?_ ?_ hid ht hprice
  · rw [Real.sq_sqrt hq.le]
    exact angular_moment hh (by linarith [c.radial]) hσ hv hc
  · intro hsmall
    rw [Real.sq_sqrt hq.le]
    have hb : ∑ i, fStar i ≤ 41/100 := by
      rw [hfStar]
      exact (regular_budget r hn₀.le hr.2.1 hf₀ hF).le.trans
        (by cases r <;> norm_num [Band.row])
    have he := (Real.sqrt_le_iff.mp hsmall).2
    exact row_control hh hh₀ hfour hfour₀ hlog hkd (by linarith only [he]) hn c₀ hu hb hs₀ hm

end

end SphericalCovering.AngularLoss
