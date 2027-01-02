module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Angular comparison: tangent excess, weighted cones and the price loss

This file proves implications, not the analytic estimates for the simplex laws.
The tangent and marginal survival inequalities, the angular price identities,
the log-concave moment bound and the transport error estimates are inputs.
The two cone inequalities can be supplied pointwise under a probability law.
All constants, including the upper bounds replacing square roots, are rational.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory

noncomputable section

/-- The uniform comparisons use two different rows for the 2000 cone.
The original calibration row is included separately because its support is sharper. -/
inductive Band where
  | calibration | initial | low | high | bridge

structure Constants where
  nMin : ℝ
  nMax : ℝ
  center : ℝ
  delta : ℝ
  excursion : ℝ
  first : ℝ
  pCap : ℝ
  intercept : ℝ
  slopeCost : ℝ
  floor : ℝ
  av : ℝ
  aj : ℝ
  transport : ℝ
  qRoot : ℝ
  jRoot : ℝ
  loss : ℝ

def Band.row : Band → Constants
  | .calibration => ⟨55, 600, 179/1000, 18/100, 3/10, 26/100, 19/100,
      44/100, 8/10, 435/1000, 500, 18/100, 5/1000000, 588/10, 4984/10000, 851/1000⟩
  | .initial => ⟨46, 599, 179/1000, 18/100, 3/10, 26/100, 19/100,
      44/100, 8/10, 434/1000, 500, 18/100, 5/1000000, 588/10, 4984/10000, 853/1000⟩
  | .low => ⟨46, 399, 309/1000, 31/100, 4/10, 52/100, 34/100,
      46/100, 187/100, 436/1000, 2000, 15/100, 3/1000000, 1297/10, 502/1000, 896/1000⟩
  | .high => ⟨181, 321, 389/1000, 39/100, 45/100, 71/100, 44/100,
      455/1000, 187/100, 447/1000, 2000, 15/100, 3/1000000, 1372/10, 53104/100000, 980/1000⟩
  | .bridge => ⟨101, 399, 405/1000, 41/100, 453/1000, 75/100, 455/1000,
      47/100, 187/100, 456/1000, 2500, 15/100, 21/10000000, 1546/10, 53526/100000, 970/1000⟩

def eps : ℝ := 1/10000000000
def etaMax : ℝ := 1/100000
def theta : ℝ := 22/100
def jError : ℝ := 1/1000000

def Constants.cq (c : Constants) : ℝ := 5 * c.av * (1 + 2 * c.pCap)

theorem q_coefficients : Band.initial.row.cq = 3450 ∧ Band.low.row.cq = 16800 ∧
    Band.high.row.cq = 18800 ∧ Band.bridge.row.cq = 23875 ∧
    Band.calibration.row.cq = 3450 := by
  norm_num [Band.row, Constants.cq]

/-- Passing from the scalar center certificate to the regular tangent budget. -/
theorem regular_budget (r : Band) {n F f₀ : ℝ} (hn : 0 ≤ n) (hmax : n ≤ r.row.nMax)
    (hf : n * (1 - f₀) ≤ r.row.center) (hF : |F - 1| ≤ eps) :
    n * (F - f₀) < r.row.delta := by
  have hm : r.row.center + r.row.nMax * eps < r.row.delta := by
    cases r <;> norm_num [Band.row, eps]
  linarith only [hm, hf, mul_le_mul_of_nonneg_left (abs_le.mp hF).2 hn,
    mul_le_mul_of_nonneg_right hmax (show 0 ≤ eps by norm_num [eps])]

variable {ι : Type*} [Fintype ι]

/-- Signed Gram condition (M), with the positive denominator cleared. -/
def Signed (G : (ι → ℝ) → (ι → ℝ)) (K : ℝ) : Prop :=
  ∀ y, K * (∑ i, y i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, y i * G y i

/-- All quantities are expectations; `f` is measured from the value at the
root, `u` is the magnitude of the negative tangent slope of ℓ, and `x` is
normalized by Kℓ. The angular identities and inequalities here refer to the
law being compared, not to the auxiliary polynomial price P. -/
structure Centroid (G : (ι → ℝ) → (ι → ℝ)) (K ℓ β u σ : ℝ)
    (b x f p : ι → ℝ) : Prop where
  kpos : 0 < K
  root : 93/100 ≤ ℓ
  beta : 55/100 ≤ β
  slope : 0 ≤ u
  radial : 45/46 ≤ σ
  curvature : 2 ≤ β * K * u * (K * ℓ)
  coordinate : ∀ i, G b i = K * ℓ * (1 + x i)
  survival : ∀ i, σ ^ 2 * b i * G b i ≤ K
  fTangent : ∀ i, β * (1 + K * u) * (K * ℓ * x i) ≤ f i
  lTangent : ∀ i, ℓ - u * (K * ℓ * x i) ≤ b i
  excess : ∀ i, p i = f i + β * K * (b i - ℓ - ℓ * x i)

variable {G : (ι → ℝ) → (ι → ℝ)} {K ℓ β u σ : ℝ} {b x f p : ι → ℝ}

private def corrected (K ℓ β b x f : ℝ) : ℝ :=
  f + β * K * (2 * b - ℓ - (1 + x) * b)

private theorem correction_sum (hM : Signed G K) (c : Centroid G K ℓ β u σ b x f p)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    ∑ i, corrected K ℓ β (b i) (x i) (f i) ≤ ∑ i, f i := by
  have hl : 0 < ℓ := by linarith [c.root]
  have hb : 0 < β := by linarith [c.beta]
  have hm := hM b
  have he : (∑ i, b i * G b i) = K * ℓ * ∑ i, (1 + x i) * b i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [c.coordinate]; ring
  rw [he] at hm
  have aux : 2 * (∑ i, b i) - Fintype.card ι * ℓ - ∑ i, (1 + x i) * b i ≤ 0 := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos c.kpos hl) hn)
    linarith only [hm, mul_nonneg c.kpos.le (sq_nonneg ((∑ i, b i) - Fintype.card ι * ℓ))]
  simp only [corrected, sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb c.kpos).le aux)

omit [Fintype ι] in
/-- Large normalized coordinates are ruled out by the marginal survival bound,
not by assuming that the small branch of the tangent formula applies. -/
private theorem branches (c : Centroid G K ℓ β u σ b x f p) (i : ι) :
    0 ≤ p i ∧
    (if 1 < x i then (2 : ℝ) else 2 * x i ^ 2) ≤ corrected K ℓ β (b i) (x i) (f i) := by
  have hl : 0 < ℓ := by linarith [c.root]
  have hb : 0 < β := by linarith [c.beta]
  have hk := mul_pos hb c.kpos
  have ht := mul_le_mul_of_nonneg_left (c.lTangent i) hk.le
  constructor
  · linarith only [ht, c.fTangent i, c.excess i]
  unfold corrected
  split_ifs with hx
  · have hs : 45/46 ≤ σ := c.radial
    have hσ := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 45/46) (by linarith : 0 ≤ σ)).mpr hs
    have hℓ := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 93/100) hl.le).mpr c.root
    have hsℓ : 1 < 2 * σ ^ 2 * ℓ ^ 2 := by
      linarith only [mul_le_mul hσ hℓ (sq_nonneg _) (sq_nonneg _)]
    have hsurv := c.survival i
    rw [c.coordinate] at hsurv
    have hbi : b i ≤ ℓ := by
      by_contra! hab
      have h1 := mul_le_mul_of_nonneg_left hsℓ.le c.kpos.le
      have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ 1 + x i by linarith)
        (show 0 ≤ σ ^ 2 * K * ℓ ^ 2 by have := c.kpos; positivity)
      have h3 := mul_lt_mul_of_pos_left hab
        (show 0 < σ ^ 2 * K * ℓ * (1 + x i) by
          have := c.kpos; have : 0 < σ := by linarith
          have : 0 < 1 + x i := by linarith
          positivity)
      linarith only [hsurv, h1, h2, h3]
    linarith only [c.fTangent i, c.curvature,
      mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hbi)),
      mul_nonneg (show 0 ≤ β * K * u * (K * ℓ) by linarith [c.curvature])
        (sub_nonneg.mpr hx.le)]
  · linarith only [c.fTangent i, mul_le_mul_of_nonneg_left ht
      (sub_nonneg.mpr (le_of_not_gt hx)), mul_le_mul_of_nonneg_right c.curvature (sq_nonneg (x i))]

omit [Fintype ι] in
private theorem small_branch (c : Centroid G K ℓ β u σ b x f p) (i : ι)
    {a : ℝ} (ha : 0 ≤ a) (hx : x i ≤ a) :
    (1 - a) * p i ≤ corrected K ℓ β (b i) (x i) (f i) ∧
    p i - p i ^ 2 / 8 ≤ corrected K ℓ β (b i) (x i) (f i) := by
  have hk := mul_pos (show 0 < β by linarith [c.beta]) c.kpos
  have ht := mul_le_mul_of_nonneg_left (c.lTangent i) hk.le
  have hp := (branches c i).1
  have hq := mul_le_mul_of_nonneg_right c.curvature (sq_nonneg (x i))
  unfold corrected
  by_cases hz : 0 ≤ x i
  · have he := mul_le_mul_of_nonneg_left (c.fTangent i) hz
    have hpx := congrArg (fun t : ℝ => x i * t) (c.excess i)
    constructor
    · linarith only [he, hpx, hq, c.excess i, mul_le_mul_of_nonneg_right hx hp, sq_nonneg (x i)]
    · linarith only [he, hpx, hq, c.excess i, sq_nonneg (p i - 4 * x i)]
  · have he := mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr (lt_of_not_ge hz).le)
    constructor
    · linarith only [he, hq, c.excess i, mul_nonneg ha hp, sq_nonneg (x i)]
    · linarith only [he, hq, c.excess i, sq_nonneg (p i), sq_nonneg (x i)]

/-- Two passes: first control the normalized coordinates, then use the
quadratic lower bound on each corrected tangent excess. -/
theorem tangent_bootstrap (r : Band) (hM : Signed G K) (c : Centroid G K ℓ β u σ b x f p)
    (hn : 0 < (Fintype.card ι : ℝ)) (hf : ∑ i, f i ≤ r.row.delta) :
    (∀ i, 0 ≤ p i) ∧ (∀ i, |x i| ≤ r.row.excursion) ∧ ∑ i, p i < r.row.pCap := by
  obtain ⟨hd, ha, ha', hd', hf₁, hf₂, hf₃⟩ :
      r.row.delta < 2 ∧ 0 ≤ r.row.excursion ∧ r.row.excursion < 1 ∧
      r.row.delta ≤ 2 * r.row.excursion ^ 2 ∧
      r.row.delta ≤ (1 - r.row.excursion) * r.row.first ∧ r.row.first < 8 ∧
      r.row.delta < (1 - r.row.first / 8) * r.row.pCap := by
    cases r <;> norm_num [Band.row]
  let J := fun i => corrected K ℓ β (b i) (x i) (f i)
  have hJ : ∑ i, J i ≤ r.row.delta := (correction_sum hM c hn).trans hf
  have hp : ∀ i, 0 ≤ p i := fun i => (branches c i).1
  have hpos : ∀ i, 0 ≤ J i := by
    intro i
    refine le_trans ?_ (branches c i).2
    split <;> positivity
  have hx : ∀ i, |x i| ≤ r.row.excursion := by
    intro i
    have ht := (branches c i).2.trans ((single_le_sum (f := J) (fun j _ => hpos j)
      (mem_univ i)).trans hJ)
    split at ht
    · exact False.elim (hd.not_ge ht)
    · exact (sq_le_sq₀ (abs_nonneg _) ha).mp (by rw [sq_abs]; linarith only [ht, hd'])
  have hsmall := fun i => small_branch c i ha ((le_abs_self _).trans (hx i))
  have hfirst : ∑ i, p i ≤ r.row.first := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
    rw [Finset.mul_sum]
    exact (sum_le_sum fun i _ => (hsmall i).1).trans (hJ.trans hf₁)
  refine ⟨hp, hx, ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 - r.row.first / 8 by linarith)
  rw [Finset.mul_sum]
  refine lt_of_le_of_lt (sum_le_sum ?_) (hJ.trans_lt hf₃)
  intro i _
  have hi := (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans hfirst
  refine le_trans ?_ (hsmall i).2
  linarith only [mul_le_mul_of_nonneg_left hi (hp i)]

/-- The tangent for the price bounds the sum of displacements. Applying the
other tangent gives the stated bound on the mean, with denominators cleared. -/
theorem tangent_mean (c : Centroid G K ℓ β u σ b x f p) {Δ S : ℝ}
    (hf : ∑ i, f i ≤ Δ) (hd : 0 ≤ Δ) (hs : (Fintype.card ι : ℝ) * S = ∑ i, b i) :
    (Fintype.card ι : ℝ) * β * (ℓ - S) ≤ u * Δ := by
  have hb : 0 < β := by linarith [c.beta]
  have hz := (sum_le_sum (s := univ) fun i _ => c.fTangent i).trans hf
  rw [← Finset.mul_sum] at hz
  have hu := mul_nonneg c.kpos.le c.slope
  have hz' : β * (∑ i, K * ℓ * x i) ≤ Δ := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + K * u by linarith)
    linarith only [hz, mul_nonneg hu hd]
  have hmean := sum_le_sum (s := univ) fun i _ => c.lTangent i
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hs] at hmean
  linarith only [mul_le_mul_of_nonneg_left hmean hb.le, mul_le_mul_of_nonneg_left hz' c.slope]

/-- Support after adding the centering constant and reserving the PSD shift.
For the initial rows `slope * u ≤ 5 * .16`; for the other rows it is
bounded by `(1.7 K) * (1.1 / K)`. -/
theorem support_floor (r : Band) (c : Centroid G K ℓ β u σ b x f p)
    {S B slope shift η : ℝ} (hn : r.row.nMin ≤ (Fintype.card ι : ℝ))
    (hf : ∑ i, f i ≤ r.row.delta) (hs : (Fintype.card ι : ℝ) * S = ∑ i, b i)
    (hslope : 0 ≤ slope) (hcost : slope * u ≤ r.row.slopeCost)
    (hsupport : r.row.intercept + slope * (S - ℓ) ≤ B)
    (hshift : |shift| ≤ eps) (heta : η ≤ etaMax) :
    r.row.floor < B + shift - η := by
  obtain ⟨hmin, hd, hgap, hnum⟩ : 0 < r.row.nMin ∧ 0 ≤ r.row.delta ∧
      0 < r.row.intercept - eps - etaMax - r.row.floor ∧
      r.row.slopeCost * r.row.delta < r.row.nMin * (55/100) *
        (r.row.intercept - eps - etaMax - r.row.floor) := by
    cases r <;> norm_num [Band.row, eps, etaMax]
  have hm := tangent_mean c hf hd hs
  have he := mul_le_mul hn c.beta (by norm_num) (hmin.le.trans hn)
  by_contra! h
  have hbound : r.row.intercept - eps - etaMax - r.row.floor ≤ slope * (ℓ - S) := by
    linarith only [hsupport, h, (abs_le.mp hshift).1, heta]
  linarith only [hnum, mul_le_mul_of_nonneg_right he hgap.le,
    mul_le_mul_of_nonneg_left hbound (mul_nonneg (hmin.le.trans hn)
      (show 0 ≤ β by linarith [c.beta])), mul_le_mul_of_nonneg_left hm hslope,
    mul_le_mul_of_nonneg_right hcost hd]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The regular law supplies a centering constant without changing the
off-diagonal difference. -/
theorem center_auxiliary {j₀ : Ω → ℝ} (hj : Integrable j₀ μ)
    (hsmall : ∀ᵐ w ∂μ, |j₀ w| ≤ eps) :
    let c := ∫ w, j₀ w ∂μ
    |c| ≤ eps ∧ (∫ w, j₀ w - c ∂μ) = 0 ∧ ∀ a b : ℝ, (a - c) - (b - c) = a - b := by
  have hl := integral_mono_ae (integrable_const (-eps)) hj
    (hsmall.mono fun _ h => (abs_le.mp h).1)
  have hu := integral_mono_ae hj (integrable_const eps)
    (hsmall.mono fun _ h => (abs_le.mp h).2)
  simp only [integral_const, probReal_univ, one_smul] at hl hu
  refine ⟨abs_le.mpr ⟨hl, hu⟩, ?_, fun a b => by ring⟩
  rw [integral_sub hj (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Integrate the support inequality before paying for centering. -/
theorem mean_support {B S : Ω → ℝ} {a s l : ℝ}
    (hB : Integrable B μ) (hS : Integrable S μ)
    (hs : ∀ᵐ w ∂μ, a + s * (S w - l) ≤ B w) :
    a + s * ((∫ w, S w ∂μ) - l) ≤ ∫ w, B w ∂μ := by
  have ht : Integrable (fun w => s * (S w - l)) μ := (hS.sub (integrable_const l)).const_mul s
  have h : (∫ w, a + s * (S w - l) ∂μ) ≤ ∫ w, B w ∂μ :=
    integral_mono_ae ((integrable_const a).add ht) hB hs
  rwa [integral_add (integrable_const a) ht,
    integral_const_mul, integral_sub hS (integrable_const l), integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at h

/-- Weighted Cauchy for the two cones. Only first moments are required:
integrate a supporting quadratic instead of dividing by the random weight. -/
theorem weighted_cone {p P y : Ω → ℝ} {a : ℝ}
    (hp : Integrable p μ) (hP : Integrable P μ) (hy : Integrable y μ)
    (hp₀ : ∀ᵐ w ∂μ, 0 ≤ p w)
    (hcone : ∀ᵐ w ∂μ, y w ^ 2 ≤ a * (1 + 2 * p w) * P w) :
    (∫ w, y w ∂μ) ^ 2 ≤ a * (1 + 2 * ∫ w, p w ∂μ) * ∫ w, P w ∂μ := by
  let t := 1 + 2 * ∫ w, p w ∂μ
  let r := ∫ w, y w ∂μ
  have ht : 0 < t := by
    unfold t
    have := integral_nonneg_of_ae hp₀
    positivity
  have hw : Integrable (fun w => 1 + 2 * p w) μ := (integrable_const (1 : ℝ)).add (hp.const_mul 2)
  have h : (∫ w, (2 * r * t) * y w ∂μ) ≤
      ∫ w, r ^ 2 * (1 + 2 * p w) + (t ^ 2 * a) * P w ∂μ := by
    have hi : Integrable (fun w => r ^ 2 * (1 + 2 * p w) + (t ^ 2 * a) * P w) μ :=
      (hw.const_mul _).add (hP.const_mul _)
    apply integral_mono_ae (hy.const_mul _) hi
    filter_upwards [hp₀, hcone] with w h0 hc
    apply le_of_mul_le_mul_left _ (show 0 < 1 + 2 * p w by linarith)
    linarith only [sq_nonneg (r * (1 + 2 * p w) - t * y w),
      mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  rw [integral_const_mul, integral_add (hw.const_mul _) (hP.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) (hp.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  apply le_of_mul_le_mul_left _ ht
  change 2 * r * t * r ≤ r ^ 2 * t + t ^ 2 * a * (∫ w, P w ∂μ) at h
  change t * r ^ 2 ≤ t * (a * t * (∫ w, P w ∂μ))
  linarith only [h]

end Probability

/-- The comparison Gram is `d I + a 11ᵀ`, with `d + n a = K`. -/
def gram (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (d a : ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  D y i + d * y i + a * ∑ j, y j

variable {D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {d a : ℝ}

/-- Applying (M) at a signed test vector, then projecting off constants.
One may subtract any constant from the vector in the squared term. -/
theorem signed_shift (hM : Signed (gram D d a) K) (hd : 0 ≤ d)
    (hk : d + (Fintype.card ι : ℝ) * a = K) (hn : 0 < (Fintype.card ι : ℝ))
    (y : ι → ℝ) (c : ℝ) :
    0 ≤ (∑ i, y i * D y i) + d * ∑ i, (y i - c) ^ 2 := by
  have hg : (∑ i, y i * gram D d a y i) =
      (∑ i, y i * D y i) + d * (∑ i, y i ^ 2) + a * (∑ i, y i) ^ 2 := by
    rw [show a * (∑ i, y i) ^ 2 = (a * ∑ i, y i) * ∑ i, y i by ring,
      Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold gram; ring
  have he : (∑ i, (y i - c) ^ 2) =
      (∑ i, y i ^ 2) - 2 * c * (∑ i, y i) + Fintype.card ι * c ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hm := hM y
  rw [hg, ← hk] at hm
  rw [he]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hm, mul_nonneg hd (sq_nonneg ((∑ i, y i) - Fintype.card ι * c))]

/-- The signed PSD completion before inserting any numeric error bounds.
`w` is the shifted vector ξ − η1 and `c` is b̄ − η. -/
theorem psd_completion (hM : Signed (gram D d a) K) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : d + (Fintype.card ι : ℝ) * a = K) (hn : 0 < (Fintype.card ι : ℝ))
    (w : ι → ℝ) (c : ℝ) :
    0 ≤ (∑ i, (w i - c + theta * D w i) ^ 2) +
      4 * theta * (1 - theta) * c * (∑ i, D w i) := by
  have h := signed_shift hM hd hk hn w c
  have h' := mul_le_mul_of_nonneg_right hd'
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (w i - c))
  have he : (∑ i, (w i - c + theta * D w i) ^ 2) +
      4 * theta * (1 - theta) * c * (∑ i, D w i) =
      (∑ i, ((1 - 2 * theta) * (w i - c) - theta * D w i) ^ 2) +
      4 * theta * (1 - theta) * ((∑ i, w i * D w i) + ∑ i, (w i - c) ^ 2) := by
    rw [← sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _)
    (mul_nonneg (by norm_num [theta]) (by linarith only [h, h']))

/-- Squared triangle inequality in rational form, including the case P = 0. -/
private theorem combine {v w : ι → ℝ} {a b P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : ∑ i, v i ^ 2 ≤ a ^ 2 * P) (hw : ∑ i, w i ^ 2 ≤ b ^ 2 * P) :
    ∑ i, (v i + w i) ^ 2 ≤ (a + b) ^ 2 * P := by
  have h : a * b * (∑ i, (v i + w i) ^ 2) ≤
      (a + b) * (b * (∑ i, v i ^ 2) + a * (∑ i, w i ^ 2)) := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (b * v i - a * w i)]
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv hb.le)
    (mul_le_mul_of_nonneg_left hw ha.le)) (add_pos ha hb).le
  exact h'.trans_eq (by ring)

/-- Mean values of the two cones. `P` denotes the per-coordinate auxiliary
price, `v` the mean absolute angular displacement, and `j` the mean difference
from the diagonal auxiliary. -/
structure ConeMeans (r : Band) (p P v j : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ P i
  displacement : ∀ i, v i ^ 2 ≤ r.row.av * (1 + 2 * p i) * P i
  auxiliary : ∀ i, j i ^ 2 ≤ r.row.aj * (1 + 2 * p i) * P i

omit [Fintype ι] in
theorem cone_means {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (r : Band) (p P v j : ι → Ω → ℝ)
    (hp : ∀ i, Integrable (p i) μ) (hP : ∀ i, Integrable (P i) μ)
    (hv : ∀ i, Integrable (v i) μ) (hj : ∀ i, Integrable (j i) μ)
    (hp₀ : ∀ i, ∀ᵐ w ∂μ, 0 ≤ p i w) (hP₀ : ∀ i, ∀ᵐ w ∂μ, 0 ≤ P i w)
    (hv' : ∀ i, ∀ᵐ w ∂μ, v i w ^ 2 ≤ r.row.av * (1 + 2 * p i w) * P i w)
    (hj' : ∀ i, ∀ᵐ w ∂μ, j i w ^ 2 ≤ r.row.aj * (1 + 2 * p i w) * P i w) :
    ConeMeans r (fun i => ∫ w, p i w ∂μ) (fun i => ∫ w, P i w ∂μ)
      (fun i => ∫ w, v i w ∂μ) (fun i => ∫ w, j i w ∂μ) :=
  ⟨fun i => integral_nonneg_of_ae (hP₀ i),
   fun i => weighted_cone (hp i) (hP i) (hv i) (hp₀ i) (hv' i),
   fun i => weighted_cone (hp i) (hP i) (hj i) (hp₀ i) (hj' i)⟩

variable {r : Band} {P v j j₀ ξ : ι → ℝ} {q₂ B η : ℝ}

/-- The factor five is the log-concave moment comparison, not a property
of arbitrary pointwise cones. -/
theorem cone_totals (cones : ConeMeans r p P v j)
    (hp : ∀ i, 0 ≤ p i) (hcap : ∑ i, p i ≤ r.row.pCap)
    (hmoment : q₂ ≤ 5 * ∑ i, v i ^ 2) :
    q₂ ≤ r.row.cq * (∑ i, P i) ∧
    ∑ i, j i ^ 2 ≤ r.row.aj * (1 + 2 * r.row.pCap) * ∑ i, P i := by
  have one {a : ℝ} {w : ι → ℝ} (ha : 0 ≤ a)
      (hw : ∀ i, w i ^ 2 ≤ a * (1 + 2 * p i) * P i) :
      ∑ i, w i ^ 2 ≤ a * (1 + 2 * r.row.pCap) * ∑ i, P i := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => (hw i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ ha) (cones.nonneg i))
    have hi := (single_le_sum (f := p) (fun k _ => hp k) (mem_univ i)).trans hcap
    linarith only [hi]
  refine ⟨?_, one (by cases r <;> norm_num [Band.row]) cones.auxiliary⟩
  have hv := one (by cases r <;> norm_num [Band.row]) cones.displacement
  unfold Constants.cq
  linarith only [hmoment, hv]

def Constants.bracket (c : Constants) : ℝ :=
  c.jRoot + (jError + 3 * theta * etaMax) * c.qRoot

/-- Rational upper bounds for both square roots, and the resulting total
coefficient loss including the transport term. -/
theorem loss_arithmetic (r : Band) :
    0 < r.row.jRoot ∧ 0 < r.row.qRoot ∧
    r.row.aj * (1 + 2 * r.row.pCap) ≤ r.row.jRoot ^ 2 ∧
    r.row.cq ≤ r.row.qRoot ^ 2 ∧ 0 < r.row.floor ∧ 0 ≤ r.row.transport ∧
    0 < r.row.loss - r.row.transport * r.row.cq ∧ r.row.loss < 1 ∧
    r.row.bracket ^ 2 <
      4 * theta * (1 - theta) * r.row.floor * (r.row.loss - r.row.transport * r.row.cq) := by
  cases r <;> norm_num [Band.row, Constants.bracket, Constants.cq, jError, theta, etaMax]

/-- Use the row-sum estimate only where η is nonzero. -/
private theorem row_error (hq : 0 ≤ q₂) (he : 0 ≤ η) (he' : η ≤ etaMax)
    (hrow : η = 0 ∨ (∑ i, D 1 i ^ 2) ≤ 9 * q₂) :
    ∑ i, (-(theta * η) * D 1 i) ^ 2 ≤ (3 * theta * etaMax) ^ 2 * q₂ := by
  simp only [mul_pow, neg_sq, ← Finset.mul_sum]
  rcases hrow with h | h
  · rw [h]
    have ht : 0 ≤ theta := by norm_num [theta]
    have hm : 0 ≤ etaMax := by norm_num [etaMax]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  · have he2 := (sq_le_sq₀ he (he.trans he')).mpr he'
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg η)
    have h2 := mul_le_mul_of_nonneg_right he2 (show 0 ≤ 9 * q₂ by positivity)
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg theta)]

/-- The finite-vector triangle step, keeping the centering error and the
shift of the row sums separate from the polynomial cone. -/
theorem shifted_auxiliary (hP : 0 ≤ ∑ i, P i) (hq : 0 ≤ q₂)
    (hqc : q₂ ≤ r.row.cq * (∑ i, P i))
    (hj : ∑ i, j i ^ 2 ≤ r.row.aj * (1 + 2 * r.row.pCap) * ∑ i, P i)
    (hj₀ : ∑ i, j₀ i ^ 2 ≤ jError ^ 2 * q₂)
    (he : 0 ≤ η) (he' : η ≤ etaMax) (hrow : η = 0 ∨ (∑ i, D 1 i ^ 2) ≤ 9 * q₂)
    (hid : ∀ i, ξ i - B + theta * D ξ i = j i + j₀ i) :
    let w := ξ - η • (1 : ι → ℝ)
    ∑ i, (w i - (B - η) + theta * D w i) ^ 2 ≤ r.row.bracket ^ 2 * (∑ i, P i) := by
  obtain ⟨hjpos, hqpos, hj2, hq2, _⟩ := loss_arithmetic r
  have hsmall := combine (v := j₀) (w := fun i => -(theta * η) * D 1 i)
    (show 0 < jError by norm_num [jError])
    (show 0 < 3 * theta * etaMax by norm_num [theta, etaMax]) hj₀ (row_error hq he he' hrow)
  have herr : ∑ i, (j₀ i + -(theta * η) * D 1 i) ^ 2 ≤
      ((jError + 3 * theta * etaMax) * r.row.qRoot) ^ 2 * (∑ i, P i) := by
    refine hsmall.trans ?_
    rw [mul_pow, mul_assoc _ (r.row.qRoot ^ 2)]
    exact mul_le_mul_of_nonneg_left (hqc.trans (mul_le_mul_of_nonneg_right hq2 hP)) (sq_nonneg _)
  have h := combine (v := j) (w := fun i => j₀ i + -(theta * η) * D 1 i)
    hjpos (show 0 < (jError + 3 * theta * etaMax) * r.row.qRoot by
      apply mul_pos _ hqpos; norm_num [theta, jError, etaMax])
    (hj.trans (mul_le_mul_of_nonneg_right hj2 hP)) herr
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i _
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  congr 1
  linarith only [hid i]

/-- Completion of squares including the price identity. `L` is the signed sum
of the F and g transport errors. Neither its sign nor a prior bound on the
sum of the Dξ coordinates is assumed. -/
theorem price_gap (hM : Signed (gram D d a) K) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : d + (Fintype.card ι : ℝ) * a = K) (hn : 0 < (Fintype.card ι : ℝ))
    (cones : ConeMeans r p P v j) (hp : ∀ i, 0 ≤ p i) (hcap : ∑ i, p i ≤ r.row.pCap)
    (hq : 0 ≤ q₂) (hmoment : q₂ ≤ 5 * ∑ i, v i ^ 2)
    (hj₀ : ∑ i, j₀ i ^ 2 ≤ jError ^ 2 * q₂)
    (he : 0 ≤ η) (he' : η ≤ etaMax) (hrow : η = 0 ∨ (∑ i, D 1 i ^ 2) ≤ 9 * q₂)
    (hb : r.row.floor ≤ B - η) (hid : ∀ i, ξ i - B + theta * D ξ i = j i + j₀ i)
    {gap L : ℝ} (htransport : -(r.row.transport * q₂) - η * (∑ i, D 1 i) / 5 ≤ L)
    (hprice : gap = (∑ i, P i) + L + ∑ i, D ξ i) :
    4/5 * η * (∑ i, D 1 i) + (1 - r.row.loss) * (∑ i, P i) ≤ gap := by
  have hP := sum_nonneg (s := univ) fun i _ => cones.nonneg i
  obtain ⟨hqc, hj⟩ := cone_totals cones hp hcap hmoment
  have haux := shifted_auxiliary hP hq hqc hj hj₀ he he' hrow hid
  obtain ⟨_, _, _, _, hf, ht, hc, _, hloss⟩ := loss_arithmetic r
  let w := ξ - η • (1 : ι → ℝ)
  have hpsd := psd_completion hM hd hd' hk hn w (B - η)
  have hs : ∑ i, D w i = (∑ i, D ξ i) - η * (∑ i, D 1 i) := by
    simp only [w, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sum_sub_distrib, Finset.mul_sum]
  have hz : -(r.row.loss - r.row.transport * r.row.cq) * (∑ i, P i) ≤ ∑ i, D w i := by
    have hθ : 0 < 4 * theta * (1 - theta) := by norm_num [theta]
    apply le_of_mul_le_mul_left _ (mul_pos hθ (hf.trans_le hb))
    have hmono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb hθ.le) hc.le
    have hcoef := mul_le_mul_of_nonneg_right (hloss.le.trans hmono) hP
    exact le_trans (by linarith only [hcoef]) <|
      le_trans (neg_le_neg haux) (neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact hpsd))
  rw [hs] at hz
  linarith only [hz, mul_le_mul_of_nonneg_left hqc ht, htransport, hprice]

/-- Bounds before absorbing errors into the price. The small-q inputs are
the analytic Hellinger, entropy, Taylor and covariance estimates summed with
their actual dimensional factors. For large q there is no row-sum input. -/
def Transport (n K d σ q U L J η : ℝ) : Prop :=
  if q ≤ 1/5 then
    η = etaMax ∧
    -(eps * ((32/100 * Real.sqrt (10*n) + 4) / σ + 2*n + 6 +
        4 * Real.sqrt n / Real.sqrt (K*d)) * q^2) -
      eps * (Real.sqrt (K/d) / σ + 1/(2*d) + n * Real.sqrt (1 + 2/n) / d) * U ≤ L ∧
    J ≤ ((64/100 * Real.sqrt n + 2) * eps * q)^2
  else
    η = 0 ∧ -(2*n*eps) - Real.sqrt n * eps * q ≤ L ∧
    J ≤ (2 * Real.sqrt n * eps)^2

theorem transport_arithmetic {n q U L J : ℝ} (hn : r.row.nMin ≤ n) (hn' : n ≤ r.row.nMax)
    (hK : K ≤ 30) (hd : 4/5 ≤ d) (hkd : 5 ≤ K * d) (hs : 45/46 ≤ σ)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (ht : Transport n K d σ q U L J η) :
    0 ≤ η ∧ η ≤ etaMax ∧ J ≤ jError ^ 2 * q ^ 2 ∧
    -(r.row.transport * q ^ 2) - η * U / 5 ≤ L := by
  obtain ⟨hlo, hhi, hnear, hfar⟩ :
      46 ≤ r.row.nMin ∧ r.row.nMax ≤ 600 ∧ eps * 1316 ≤ r.row.transport ∧
      eps * (50 * r.row.nMax + 125) ≤ r.row.transport := by
    cases r <;> norm_num [Band.row, eps]
  have h1 := hlo.trans hn
  have h2 := hn'.trans hhi
  have h3 : 0 < n := by linarith only [h1]
  have hr : Real.sqrt n ≤ 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h2]⟩
  have he : 0 ≤ eps := by norm_num [eps]
  have hm : 0 ≤ etaMax := by norm_num [etaMax]
  have hj : 0 ≤ jError := by norm_num [jError]
  unfold Transport at ht
  split at ht
  · obtain ⟨rfl, hL, hJ⟩ := ht
    refine ⟨hm, le_rfl, hJ.trans ?_, ?_⟩
    · rw [← mul_pow]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      apply mul_le_mul_of_nonneg_right _ hq
      unfold eps jError
      linarith only [hr]
    have hd₀ : 0 < d := by linarith only [hd]
    have hs₀ : 0 < σ := by linarith only [hs]
    have hq₁ : (32/100 * Real.sqrt (10*n) + 4) / σ ≤ 60 := by
      have hr' : Real.sqrt (10*n) ≤ 80 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h2]⟩
      exact (div_le_iff₀ hs₀).mpr (by linarith only [hs, hr'])
    have hq₂ : 4 * Real.sqrt n / Real.sqrt (K*d) ≤ 50 := by
      have hl : 2 ≤ Real.sqrt (K*d) := Real.le_sqrt_of_sq_le (by linarith only [hkd])
      exact (div_le_iff₀ (by linarith only [hl])).mpr (by linarith only [hr, hl])
    have hu₁ : Real.sqrt (K/d) / σ ≤ 14 := by
      have hr' : Real.sqrt (K/d) ≤ 7 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, (div_le_iff₀ hd₀).mpr (by linarith only [hK, hd])⟩
      exact (div_le_iff₀ hs₀).mpr (by linarith only [hr', hs])
    have hu₂ : 1/(2*d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hd])
    have hu₃ : n * Real.sqrt (1 + 2/n) / d ≤ 1500 := by
      have hr' : Real.sqrt (1 + 2/n) ≤ 2 := by
        have h : 2/n ≤ 1 := (div_le_iff₀ h3).mpr (by linarith only [h1])
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h]⟩
      exact (div_le_iff₀ hd₀).mpr
        (by linarith only [mul_le_mul_of_nonneg_left hr' h3.le, h2, hd])
    have hsmall := (mul_le_mul_of_nonneg_left
      (show (32/100 * Real.sqrt (10*n) + 4) / σ + 2*n + 6 +
        4 * Real.sqrt n / Real.sqrt (K*d) ≤ 1316 by linarith only [hq₁, hq₂, h2]) he).trans hnear
    have hshift : eps * (Real.sqrt (K/d) / σ + 1/(2*d) + n * Real.sqrt (1 + 2/n) / d)
        ≤ etaMax / 5 := by
      unfold eps etaMax
      linarith only [hu₁, hu₂, hu₃]
    linarith only [hL, mul_le_mul_of_nonneg_right hsmall (sq_nonneg q),
      mul_le_mul_of_nonneg_right hshift hU]
  · rename_i hlarge
    obtain ⟨rfl, hL, hJ⟩ := ht
    have hlow : 1/5 ≤ q := (lt_of_not_ge hlarge).le
    refine ⟨le_rfl, hm, hJ.trans ?_, ?_⟩
    · rw [← mul_pow]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      unfold eps jError
      linarith only [hr, hlow]
    have hsq := (sq_le_sq₀ (by norm_num) hq).mpr hlow
    have hstep : 2*n + Real.sqrt n * q ≤ (50 * r.row.nMax + 125) * q ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hr hq,
        mul_le_mul_of_nonneg_right hlow hq, mul_le_mul_of_nonneg_left hsq h3.le,
        mul_le_mul_of_nonneg_right hn' (sq_nonneg q)]
    linarith only [hL, mul_le_mul_of_nonneg_left hstep he,
      mul_le_mul_of_nonneg_right hfar (sq_nonneg q)]

/-- Quantitative strict comparison for all rows, conditional on the analytic
inputs for one simplex. Here `F` is the regular expectation, `f i` is the
expected price minus `f₀`, `B` is uncentered and `j₀` is already centered.
The argument does not require a small-deformation hypothesis. -/
theorem strict_price (hM : Signed (gram D d a) K) (hd : 4/5 ≤ d) (hd' : d ≤ 1)
    (hK : K ≤ 30) (hkd : 5 ≤ K * d)
    (hk : d + (Fintype.card ι : ℝ) * a = K)
    (hn : r.row.nMin ≤ (Fintype.card ι : ℝ)) (hn' : (Fintype.card ι : ℝ) ≤ r.row.nMax)
    (c : Centroid (gram D d a) K ℓ β u σ b x f p)
    {F f₀ S slope shift L : ℝ}
    (hf₀ : (Fintype.card ι : ℝ) * (1 - f₀) ≤ r.row.center) (hF : |F - 1| ≤ eps)
    (hs : (Fintype.card ι : ℝ) * S = ∑ i, b i) (hslope : 0 ≤ slope)
    (hcost : slope * u ≤ r.row.slopeCost) (hsupport : r.row.intercept + slope * (S - ℓ) ≤ B)
    (hshift : |shift| ≤ eps) (cones : ConeMeans r p P v j)
    {q : ℝ} (hq : 0 < q) (hmoment : q ^ 2 ≤ 5 * ∑ i, v i ^ 2)
    (hrow : q ≤ 1/5 → (∑ i, D 1 i ^ 2) ≤ 9 * q ^ 2)
    (hid : ∀ i, ξ i - (B + shift) + theta * D ξ i = j i + j₀ i)
    (ht : Transport (Fintype.card ι) K d σ q (∑ i, D 1 i) L (∑ i, j₀ i ^ 2) η)
    (hprice : (∑ i, f i) - Fintype.card ι * (F - f₀) = (∑ i, P i) + L + ∑ i, D ξ i) :
    (Fintype.card ι : ℝ) * (F - f₀) < ∑ i, f i := by
  have hn₀ : 0 < (Fintype.card ι : ℝ) :=
    lt_of_lt_of_le (by cases r <;> norm_num [Band.row]) hn
  by_contra! h
  have hf := h.trans (regular_budget r hn₀.le hn' hf₀ hF).le
  obtain ⟨hp, _, hcap⟩ := tangent_bootstrap r hM c hn₀ hf
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hU : 0 ≤ ∑ i, D 1 i := by
    simpa using signed_shift hM hd₀ hk hn₀ (1 : ι → ℝ) 1
  obtain ⟨he, he', hj₀, htransport⟩ :=
    transport_arithmetic hn hn' hK hd hkd c.radial hq.le hU ht
  have hrow' : η = 0 ∨ (∑ i, D 1 i ^ 2) ≤ 9 * q ^ 2 := by
    by_cases hq' : q ≤ 1/5
    · exact Or.inr (hrow hq')
    · rw [Transport, ite_eq_right hq'] at ht
      exact Or.inl ht.1
  have hb := support_floor r c hn hf hs hslope hcost hsupport hshift he'
  have hgap := price_gap hM hd₀ hd' hk hn₀ cones hp hcap.le (sq_nonneg q) hmoment hj₀ he he'
    hrow' hb.le hid htransport hprice
  have hP : 0 < ∑ i, P i := by
    have hqc := (cone_totals cones hp hcap.le hmoment).1
    exact pos_of_mul_pos_right ((pow_pos hq 2).trans_le hqc)
      (by cases r <;> norm_num [Constants.cq, Band.row])
  obtain ⟨_, _, _, _, _, _, _, hloss, _⟩ := loss_arithmetic r
  linarith only [h, hgap, mul_nonneg he hU, mul_pos (sub_pos.mpr hloss) hP]

end

end SphericalCovering.AngularLoss
