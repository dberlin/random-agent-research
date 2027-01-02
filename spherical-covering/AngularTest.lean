module

public import AngularTransport
public import SignedSurvival
public import AngularRatio

@[expose] public section

namespace SphericalCovering.AngularLoss

open Module MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {B : Basis (Fin n) ℝ E} {r K : ℝ} {R : Band}

/-- For the reference law exchangeability and equipartition suffice; the
actual chamber instead uses log concavity of a translated orthant. -/
theorem regular_survival {d a : ℝ} (hn : 0 < (n : ℝ)) (hk : 0 < K)
    (hd : 0 ≤ d) (he : d + n*a = K) (i : Fin n) :
    let b := angularMean (0 : Operator (Fin n)) d a K
    radialScale n ^ 2 * b i * gram 0 d a b i ≤ K := by
  intro b
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let m := radialScale n * b i
  have hM : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd (by rwa [Fintype.card_fin])
  have h := density_law hM (gram_continuous 0 d a) hk (by simpa using hn) 0
  have hμ (j : Fin n) : (∫ x, τ x * x j ∂orthant (Fin n)) = m :=
    (regular_coordinate_mean_eq d a K j i).trans (angularW_coordinate_mean hM hn hk i).2
  have hb : radialScale n * (∑ j, b j) = n*m := by
    rw [Finset.mul_sum]
    have e (j : Fin n) : radialScale n * b j = m :=
      (angularW_coordinate_mean hM hn hk j).2.symm.trans (hμ j)
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq : Integrable (fun x => gramQuadratic 0 d a x * τ x) (orthant (Fin n)) := by
    simpa only [one_mul] using (orthant_radial_moment hM hn hk
      (F := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
      (by simpa only [one_mul] using h.finite)).1
  have hi (j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun x => τ x * x j) (orthant (Fin n)) := (angularW_coordinate_mean hM hn hk j).1
  have hs : Integrable (fun x => ∑ j, τ x * x j) (orthant (Fin n)) := integrable_finsetSum _ hi
  have hle : (∫ x, 2*K*m * (∑ j, τ x * x j) - (n*K*m^2) * τ x ∂orthant (Fin n)) ≤
      ∫ x, gramQuadratic 0 d a x * τ x ∂orthant (Fin n) := by
    apply integral_mono ((hs.const_mul _).sub (h.finite.const_mul _)) hq
    intro x
    change 2*K*m * (∑ j, τ x * x j) - (n*K*m^2) * τ x ≤ gramQuadratic 0 d a x * τ x
    rw [← Finset.mul_sum]
    have hsig := hM x
    rw [Fintype.card_fin] at hsig
    unfold gramQuadratic
    apply le_of_mul_le_mul_left _ hn
    have hp : 0 < τ x := h.pos x
    linarith only [mul_le_mul_of_nonneg_right hsig hp.le,
      mul_nonneg (mul_nonneg hk.le hp.le) (sq_nonneg ((∑ j, x j)-n*m))]
  rw [integral_sub (hs.const_mul _) (h.finite.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ hi] at hle
  simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  unfold τ at hle
  rw [h.prob, orthant_equipartition hM hn hk] at hle
  have hg : radialScale n * gram 0 d a b i = K*m := by
    simp only [gram, LinearMap.zero_apply, Pi.zero_apply, zero_add]
    rw [← he]
    linarith only [congrArg (fun t : ℝ => a*t) hb, congrArg (fun t : ℝ => d*t)
      (show radialScale n*b i = m from rfl)]
  rw [show radialScale n ^ 2 * b i * gram 0 d a b i =
      m * (radialScale n * gram 0 d a b i) by unfold m; ring, hg]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hle]

/-- Only the two scalar tangent comparisons and their parametrization.
The radial and survival inequalities are not inputs to this test. -/
structure Tangents (G : (Fin n → ℝ) → (Fin n → ℝ)) (K ℓ β u : ℝ)
    (b x f p : Fin n → ℝ) : Prop where
  coordinate : ∀ i, G b i = K * ℓ * (1 + x i)
  fTangent : ∀ i, β * (1 + K * u) * (K * ℓ * x i) ≤ f i
  lTangent : ∀ i, ℓ - u * (K * ℓ * x i) ≤ b i
  excess : ∀ i, p i = f i + β * K * (b i - ℓ - ℓ * x i)

/-- Analytic and scalar inputs of the angular comparison. Both centroids use
actual ray prices with a common positive normalization. The residuals are
measured before absorption, not by assuming any gap in the final price. -/
structure Calibration (B : Basis (Fin n) ℝ E) (K : ℝ) (R : Band) where
  c : ℝ
  ℓ : ℝ
  β : ℝ
  u : ℝ
  S₀ : ℝ
  F : ℝ
  f₀ : ℝ
  S : ℝ
  slope : ℝ
  shift : ℝ
  B₀ : ℝ
  fields : DiagonalFields n K shift
  x₀ : Fin n → ℝ
  p₀ : Fin n → ℝ
  x : Fin n → ℝ
  p : Fin n → ℝ
  P : Fin n → ℝ
  j : Fin n → ℝ
  ξ : Fin n → ℝ
  pos : 0 < c
  root : 93/100 ≤ ℓ
  beta : 55/100 ≤ β
  slopeLower : 0 ≤ u
  slopeBound : u ≤ 1/5
  curvature : 2 ≤ β * K * u * (K * ℓ)
  actual : let d := regularD n K
           let a := regularA n K
           let D := chamberDeformation B d a
           Tangents (gram D d a) K ℓ β u (angularMean D d a K) x
             (fun i => c * rayMean (basisForm B) i - f₀) p
  regular : let d := regularD n K
            let a := regularA n K
            Tangents (gram (0 : Operator (Fin n)) d a) K ℓ β u (angularMean 0 d a K) x₀
              (fun i => c * rayMean (regularForm n K) i - f₀) p₀
  centre : n * (1 - f₀) ≤ R.row.center
  diagonal : |F - 1| ≤ eps
  regularPriceSum : (∑ i, (c * rayMean (regularForm n K) i - f₀)) = n * (F - f₀)
  mean₀ : n * S₀ = ∑ i : Fin n, angularMean 0 (regularD n K) (regularA n K) K i
  mean : let d := regularD n K
         let a := regularA n K
         n * S = ∑ i, angularMean (chamberDeformation B d a) d a K i
  nonneg : 0 ≤ slope
  cost : slope * u ≤ R.row.slopeCost
  support : R.row.intercept + slope * (S - ℓ) ≤ B₀
  shiftBound : |shift| ≤ eps
  cone : let d := regularD n K
         let a := regularA n K
         let D := chamberDeformation B d a
         ConeMeans R p P (angularAbsMean D d a K D) j
  balance : let D := chamberDeformation B (regularD n K) (regularA n K)
            ∀ i, ξ i - (B₀ + shift) + theta * D ξ i = j i + fields.jMean B i
  partition : let D := chamberDeformation B (regularD n K) (regularA n K)
              (∑ i, (c * rayMean (basisForm B) i - f₀)) - n * (F - f₀) =
                (∑ i, P i) + fields.loss B + ∑ i, D ξ i

theorem Calibration.strict [FiniteDimensional ℝ E] (h : Calibration B K R)
    (hr : R.Covers n K)
    (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2)
    (hu : ∀ i, ‖B i‖ = 1) (hne : ¬ RegularChamber B K) :
    regularPrice n K < price (basisForm B) := by
  obtain ⟨h₁, hf, hf₀⟩ := chamber_moments hr hs hK
  obtain ⟨hn, hk, hkn, hd, _, _, heq⟩ := hr.bounds
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hk₀ : 0 < K := by linarith
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  have hd₀ : 0 ≤ d := by unfold d; linarith
  have hm := chamber_signed hs hK d a
  have hm₀ : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd₀ (by rwa [Fintype.card_fin])
  have hrad := radialScale_bounds hn₀
  have hr₀ : 45/46 ≤ radialScale n := by
    have hh : 1/(n : ℝ) ≤ 1/46 := one_div_le_one_div_of_le (by norm_num) hn
    linarith only [hrad.1, hh]
  have hb : SignedSurvival.mean B K = radialScale n • angularMean D d a K := by
    funext i
    rw [SignedSurvival.mean, SignedSurvival.matrix_eq B d a]
    simp_rw [mul_comm _ (density _ _ _)]
    exact (angularW_coordinate_mean hm hn₀ hk₀ i).2
  have hsurv := SignedSurvival.centroid_survival
    (show Signed (SignedSurvival.matrix B) K by rwa [SignedSurvival.matrix_eq B d a])
    hk₀ hb d a
  have hsurv₀ := regular_survival hn₀ hk₀ hd₀ heq
  have hreg := regular_mean_of_angularMean hm₀ hn₀ hk₀ h.mean₀
  have he := strict_price_of_chamber hr hs hK hne
    ⟨hk₀, h.root, h.beta, h.slopeLower, hr₀, h.curvature, h.actual.coordinate,
      hsurv, h.actual.fTangent, h.actual.lTangent, h.actual.excess⟩
    ⟨hk₀, h.root, h.beta, h.slopeLower, hr₀, h.curvature, h.regular.coordinate,
      hsurv₀, h.regular.fTangent, h.regular.lTangent, h.regular.excess⟩
    h.slopeBound hrad.2 h.centre h.diagonal h.regularPriceSum h.mean₀ hreg h.mean h.nonneg
    h.cost h.support h.shiftBound h.cone (angularW_abs_mean hm hn₀ hk₀ D) h₁ hf hf₀ h.balance
    (h.fields.transport hr hs hK hu h.shiftBound) h.partition
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n : ℝ) by linarith)
  have gap := rayMean_gap B hn' (show 0 < K by linarith) (by linarith : K < (n : ℝ)) h.c h.f₀
  rw [h.regularPriceSum] at gap
  have pos : 0 < h.c * (price (basisForm B) - regularPrice n K) := gap ▸ sub_pos.mpr he
  exact sub_pos.mp (pos_of_mul_pos_right pos h.pos.le)

end SphericalCovering.AngularLoss
