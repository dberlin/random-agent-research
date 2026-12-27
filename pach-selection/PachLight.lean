module

public import PachLightTrim
public import PachLightRay
public import PachLightPayment

/-! A common open cone with simultaneous retention under determinant-power sampling. -/

@[expose] public section
namespace PachSelection
open Matrix MeasureTheory WithLp Finset
open scoped Pointwise ENNReal

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
  {Q : ∀ i : Fin d, Set (ShiftSpace i)} {A : Fin d → Set (EuclideanSpace ℝ (Fin d))}
  {a b c t ε α h H E C U : ℝ}

/-- Sum the conditional failure probabilities before choosing either the basis or shifts. -/
private theorem light_simultaneous {Ω : Type*} [Fintype Ω] {X : Type*} [MeasurableSpace X]
    (W : Ω → ℝ) (μ : Ω → Measure X) [∀ J, IsProbabilityMeasure (μ J)]
    (F : Ω → Fin d → Set X) (hW : ∀ J, 0 ≤ W J) (hZ : 0 < ∑ J, W J)
    {r : ℝ} (hfail : d*r < 1)
    (hF : ∀ i, (∑ J, W J * (μ J).real (F J i)) ≤ (∑ J, W J) * r) :
    ∃ J z, ∀ i, z ∉ F J i := by
  by_contra! hn
  have h := sum_le_sum (s := univ) (fun i _ => hF i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at h
  have hle : (∑ J, W J) ≤ ∑ J, ∑ i, W J * (μ J).real (F J i) := by
    refine sum_le_sum fun J _ => ?_
    have he : (⋃ i, F J i) = Set.univ := Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr (hn J z)
    have hu := measureReal_iUnion_fintype_le (μ := μ J) (F J)
    rw [he, probReal_univ] at hu
    rw [← mul_sum]
    exact le_mul_of_one_le_right (hW J) hu
  linarith only [hle.trans h, mul_lt_mul_of_pos_left hfail hZ]

/-- Extract the actual retained indices. The positive multipliers are the ratios of
    transverse heights, not a unit-length normalization of the candidate rows. -/
theorem light_of_success (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : d*c < 1) (hgap : d*b + b + 2*d*c*((1+d*a)/(1-d*c)) < 1)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.det ≠ 0) {z : LightShifts d}
    (hgood : ∀ i, z ∉ lightFail D i (v i) (p i) a b c α) :
    ∃ T : ∀ i, Finset (ι i), (∀ i, α/2 ≤ ∑ j ∈ T i, p i j) ∧
      ∃ r : Fin d → ℝ, ∀ J : ∀ i, ι i, (∀ i, J i ∈ T i) →
        ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => v i (J i)) = r := by
  classical
  simp only [lightFail, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hgood
  let S := lightShift z
  have hs (i j) : |S i j| ≤ a := by
    change |-(lightPad i (z i) j)| ≤ a
    rw [abs_neg]; exact ((hgood i).1.2.1 j).1
  have hss (i j) : |(S*S) i j| ≤ c := by
    change |((-lightPad i (z i)) ᵥ* S) j| ≤ c
    rw [neg_vecMul, Pi.neg_apply, abs_neg]; exact (hgood i).2.1 j
  refine ⟨fun i => lightKept D i (v i) a b c z, fun i => (hgood i).2.2,
    1 ᵥ* (1+S) ᵥ* D, fun J hJ => ?_⟩
  let Y := Matrix.of fun i => lightCandidate D i (v i (J i)) (z i)
  let s := fun i => lightRatio D i (v i (J i))
  have hpre (i) : 0 < s i ∧ s i ≤ 1 ∧ lightBox i a b (Y i) :=
    (mem_filter.mp (mem_filter.mp (hJ i)).1).2
  have hys (i j) : |(Y*S) i j| ≤ c := (mem_filter.mp (hJ i)).2 j
  obtain ⟨w,hw,he⟩ := light_positive_ray hd ha hb hc hsmall hgap hs hss (fun i => (hpre i).2.2) hys
  have hrow (i) : ((1+S+Y)*D) i = s i • v i (J i) := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) i = Pi.single i 1 := by
      ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    change ((1 : Matrix (Fin d) (Fin d) ℝ) i + S i + Y i) ᵥ* D = _
    rw [h1]
    exact lightCandidate_replace hD i (v i (J i)) (z i)
  refine ⟨fun i => w i * s i, fun i => mul_pos (hw i) (hpre i).1, ?_⟩
  rw [← he, vecMul_vecMul, vecMul_eq_sum, vecMul_eq_sum]
  exact sum_congr rfl fun i _ => by rw [hrow, mul_smul]; rfl

variable [∀ i, DecidableEq (ι i)] {good : ∀ i, Finset (ι i)}

/-- Sharp light-event payment, separate leverage charge, and simultaneous trimming.
`H` includes the reciprocal shift volume, and `E` bounds the normalized replacement
moment on the thickened body. Neither the retained index sets nor the common ray
are hypotheses. -/
theorem weighted_light_retention (hd : 0 < d) (hm : 0 < m)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => v i (J i)).det ≠ 0)
    (hU : 0 < U) (hZ : capZ p v m = U^m) (hC : 0 < C)
    (hbad : ∀ i, (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i ∉ good i), capWeight p v m J) ≤
      capZ p v m / C)
    (hE : 1 ≤ E) (hH : 0 ≤ H) (hh : 0 ≤ h)
    (hA : ∀ i, IsCompact (A i)) (hcA : ∀ i, Convex ℝ (A i)) (h0A : ∀ i, 0 ∈ A i)
    (hsym : ∀ i x, x ∈ A i → -x ∈ A i) (hvol : ∀ i, 0 < volume.real (A i))
    (hgood : ∀ i j, j ∈ good i → toLp 2 (v i j) ∈ A i)
    (hmom : ∀ i x, x ∈ A i → capMoment p v m i x.ofLp ≤ E * capZ p v m)
    (hQ : ∀ i, IsCompact (Q i))
    (hbox : ∀ i, ∀ z ∈ Q i, (∀ j, |z j| ≤ a ∧ z j ≤ b) ∧ -b ≤ ∑ j, z j)
    (hlaw : ∀ (J : ∀ i, ι i) i, ∃ μ : Measure (ShiftSpace i), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ Q i ∧ lightRows (Matrix.of fun i => v i (J i)) i z ∈ h • A i) ∧
      ‖∫ z, z ∂μ‖ ≤ t ∧ μ ≤ ENNReal.ofReal (H / volume.real (A i)) • volume)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : d*c < 1) (hgap : d*b + b + 2*d*c*((1+d*a)/(1-d*c)) < 1)
    (hμ : d*a*t ≤ c/2) (hε : 2*d*Real.exp (-(c/2)^2/(2*(d*(a^2)^2))) ≤ ε)
    (hα : 0 < α) (hpay : α*d*H*E*(1+h)^(d-1+m) ≤ U/(2*d))
    (hfail : d*(1/C+1/(2*d)+3*ε)<1) :
    ∃ T : ∀ i, Finset (ι i), (∀ i, α/2 ≤ ∑ j ∈ T i, p i j) ∧
      ∃ r : Fin d → ℝ, ∀ J : ∀ i, ι i, (∀ i, J i ∈ T i) →
        ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => v i (J i)) = r := by
  choose μ hprob hsupp hmean hdens using hlaw
  let : ∀ J i, IsProbabilityMeasure (μ J i) := hprob
  let D := fun J : ∀ i, ι i => Matrix.of fun i => v i (J i)
  let W := capWeight p v m
  let F := fun J i => lightFail (D J) i (v i) (p i) a b c α
  let ν := fun J => Measure.pi (μ J)
  have hW : ∀ J, 0 ≤ W J := capWeight_nonneg hp
  have hZ0 : 0 < ∑ J, W J := (pow_pos hU _).trans_eq hZ.symm
  have he : 0 ≤ ε := le_trans (by positivity) hε
  have hB (i) (z) (hz : z ∈ Q i) := lightBox_pad ha hb (hbox i z hz)
  have hi (J) (i) : Integrable (fun z => z) (μ J i) := by
    obtain ⟨R,hR⟩ := (hQ i).isBounded.exists_norm_le
    exact (integrable_const R).mono' aestronglyMeasurable_id ((hsupp J i).mono fun z hz => hR z hz.1)
  have ht (J) (i) (u) (hu : lightBox i a b u) : (ν J).real {z | ¬ lightTrim c u z} ≤ ε :=
    lightTrim_tail (μ J) (fun k => (hsupp J k).mono fun z hz => hB k z hz.1)
      (hi J) (hmean J) ha hc hμ hε (fun j => (hu.2.1 j).1)
  suffices ∃ J z, ∀ i, z ∉ F J i by
    obtain ⟨J,z,hz⟩ := this
    exact light_of_success hd ha hb hc hsmall hgap (hdet J) hz
  apply light_simultaneous W ν F hW hZ0 hfail
  intro i
  let L := fun J => lightEvent (D J) i (v i) (p i) (Q i) ((1+h) • A i) a b α
  have hlight : (∑ J, W J * (μ J i).real (L J)) ≤ capZ p v m / (2*d) := by
    have h := weighted_light_probability hd hm hp hs hdet hU hZ hE hH hh (hA i) (hcA i)
      (h0A i) (hvol i) (hmom i) (hQ i) (hB i) (fun J => μ J i) (fun J => hdens J i) ha hb hα
    refine h.trans ((mul_le_mul_of_nonneg_right hpay (pow_nonneg hU.le (m-1))).trans_eq ?_)
    rw [hZ, div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel hm]
  have hper (J) : W J * (ν J).real (F J i) ≤
      (if J i ∉ good i then W J else 0) + W J * (μ J i).real (L J) + W J * (3*ε) := by
    by_cases hj : J i ∈ good i
    · rw [ite_eq_right (not_not.mpr hj), zero_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hW J)
      refine light_failure_le (μ J) (hp i) hα he (hQ i).measurableSet
        ((hA i).smul _).measurableSet ?_ (ht J i)
      filter_upwards [hsupp J i] with w hw
      refine ⟨hw.1, ?_, hB i w hw.1⟩
      obtain ⟨x,hx,hx'⟩ := hw.2
      change h • x = lightRows (D J) i w at hx'
      rw [(hcA i).add_smul zero_le_one hh, one_smul, lightDir]
      exact ⟨_,hgood i (J i) hj, h • (-x), ⟨-x,hsym i x hx,rfl⟩,
        by rw [smul_neg,hx',sub_eq_add_neg]; rfl⟩
    · rw [ite_eq_left hj]
      have := hW J
      exact (mul_le_of_le_one_right this measureReal_le_one).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  refine (sum_le_sum (fun J _ => hper J)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_mul]
  refine (add_le_add_left (add_le_add (hbad i) hlight) _).trans_eq ?_
  change capZ p v m / C + capZ p v m / (2*d) + capZ p v m * (3*ε) = capZ p v m * _
  field_simp [hC.ne']

end PachSelection
