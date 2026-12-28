module

public import ApexSlopeRay
public import ApexSlopeMoment

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope
open MeasureTheory Real Filter Set Topology Finset Matrix
open scoped RealInnerProductSpace

variable {k : ℕ} {μ : Measure Radius} [IsProbabilityMeasure μ]

/-- The normalized envelope equals one at zero. `X` is the logarithm of
the full pyramid ratio, not the logarithm of the base-area ratio. -/
def profile (k : ℕ) (μ : Measure Radius) (X Y : ℝ) :=
  exp X * (∫ b, ray k X Y b ∂μ) / mass k μ

private theorem profile_zero (k : ℕ) (μ : Measure Radius) [IsProbabilityMeasure μ] :
    profile k μ 0 0 = 1 := by
  have h : ray k 0 0 = weight k := by funext b; simp [ray,root_zero,weight]
  rw [profile,h,exp_zero,one_mul]
  exact div_self (mass_pos k μ).ne'

theorem log_deriv (hk : 2 ≤ k) (X Y : ℝ) :
    HasDerivAt (fun t : ℝ => log (profile k μ (t*X) (t*Y)))
      (alpha k μ*X+beta k μ*Y) 0 := by
  have e : (∫ b, ray k (0*X) (0*Y) b ∂μ) = mass k μ := by
    simp [ray,mass,weight,root_zero]
  have d := integral_deriv (μ := μ) hk X Y
  have p : HasDerivAt (fun t : ℝ => exp (t*X)) X 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const X).exp
  have pc := (p.mul d).div_const (mass k μ)
  have hd := pc.log (show profile k μ (0*X) (0*Y) ≠ 0 by simp [profile_zero])
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply]
  rw [e,zero_mul,exp_zero,one_mul,one_mul,div_self (mass_pos k μ).ne',div_one]
  have h := (mass_pos k μ).ne'
  have l : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  unfold alpha beta
  field_simp
  ring

/-- Only log-concavity along reference rays is used. A zero endpoint needs
no hypothesis, and each positive endpoint needs only its own segment. -/
def RayConcavity (k : ℕ) (μ : Measure Radius) : Prop :=
  ∀ X Y : ℝ, exp Y < 2 → 0 < profile k μ X Y →
    ConcaveOn ℝ (Icc 0 1) (fun t : ℝ => log (profile k μ (t*X) (t*Y)))

private theorem support_line {f : ℝ → ℝ} {d : ℝ} (hc : ConcaveOn ℝ (Icc 0 1) f)
    (hd : HasDerivAt f d 0) : f 1 - f 0 ≤ d := by
  simpa [slope_def_field] using hc.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (by simp) zero_lt_one hd

theorem support (hk : 2 ≤ k) (hc : RayConcavity k μ) (X Y : ℝ) (hy : exp Y < 2) :
    profile k μ X Y ≤ exp (alpha k μ*X + beta k μ*Y) := by
  by_cases hp : 0 < profile k μ X Y
  · have h := support_line (hc X Y hy hp) (log_deriv hk X Y)
    simp only [one_mul,zero_mul,profile_zero,log_one,sub_zero] at h
    exact (log_le_iff_le_exp hp).mp h
  · exact (le_of_not_gt hp).trans (exp_pos _).le

theorem supporting_power (hk : 2 ≤ k) (hm : (∫ b, b.val ∂μ) = mean k) (hc : RayConcavity k μ)
    {R H : ℝ} (hr : 0 < R) (hh : 0 < H) (hh' : H < 2) :
    profile k μ (log R) (log H) ≤ (R * H ^ (beta k μ / alpha k μ)) ^ alpha k μ := by
  have ha := (bounds hk hm).2.2.1
  apply (support hk hc (log R) (log H) (by rwa [exp_log hh])).trans_eq
  rw [rpow_def_of_pos (mul_pos hr (rpow_pos_of_pos hh _)),log_mul hr.ne'
    (rpow_pos_of_pos hh _).ne',log_rpow hh]
  congr 1
  field_simp

abbrev Point (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Vertices (k : ℕ) := Fin (k+1) → Point k
abbrev Contacts (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℝ

/-- The remaining geometric comparison in the exact labels of the contact
system. No supporting exponents, derivative or slope bound enter here. -/
def SectionComparison (k : ℕ) (μ : Measure Radius) : Prop :=
  ∀ (x : Vertices k) (p : Point k), (ballAugment x).det ≠ 0 → ‖p‖ < 1 →
  ∀ (t : Contacts k) (z : Vertices k) (i : Fin (k+1)),
    (∀ j, i ≠ j → 0 < t i j) → z i = p + ∑ j, t i j • (x j - x i) → ‖z i‖ = 1 →
    (∀ j, i ≠ j → (k:ℝ)*t i j*⟪z i,x j - x i⟫ = 1-⟪p,z i⟫) →
    ballConeVolume x i p ≤ ballKappa k * regularSolidAngle k *
      profile k μ (log (apexPyramidRatio x t i)) (log (1-⟪p,z i⟫))

theorem apex (hk : 2 ≤ k) (hm : (∫ b, b.val ∂μ) = mean k) (hc : RayConcavity k μ)
    (hs : SectionComparison k μ) (x : Vertices k) (p : Point k) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa k * regularSolidAngle k ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ = ballKappa k * regularSolidAngle k ↔
        p = 0 ∧ ApexRegular x) := by
  by_contra fail
  have hk' : 0 < k := by omega
  obtain ⟨hp,t,z,ht,hz,hu,he,hfail⟩ := apexProduct_counterexample hk' x p hx fail
  obtain ⟨_,_,ha,_,_,hr,hr',lt⟩ := bounds hk hm
  obtain ⟨i,hi⟩ := hfail _ _ ha hr (hr'.trans lt.le)
  have hH := abs_real_inner_le_norm p (z i)
  rw [hu i,mul_one] at hH
  obtain ⟨hl,hh⟩ := abs_lt.mp (hH.trans_lt hp)
  have hR : 0 < apexPyramidRatio x t i := by
    have det := abs_pos.mpr hx
    have pos : 0 < ∏ j ∈ univ.erase i, t i j :=
      prod_pos fun j hj => ht i j (mem_erase.mp hj).1.symm
    unfold apexPyramidRatio
    positivity
  have bound := supporting_power hk hm hc hR (show 0 < 1-⟪p,z i⟫ by linarith) (by linarith)
  exact (not_lt_of_ge ((hs x p hx hp t z i (ht i) (hz i) (hu i) (he i)).trans
    (mul_le_mul_of_nonneg_left bound (mul_pos (ballKappa_pos hk') (regularSolidAngle_pos hk')).le))) hi

/-- Version with only the geometric inputs: one-dimensional simplex caps,
the regular radial coordinate, the centered comparison and log-concavity. -/
theorem apex_of_caps {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hk : 2 ≤ k) (v : Fin k → Ω → Radius) (hv : ∀ i, Measurable (v i))
    (cap : ∀ i t, t ∈ Ioc (0:ℝ) 1 → ν.real {x | t ≤ (v i x).val} = (1-t)^(k-1))
    (radius : Ω → Radius) (hr : Measurable radius)
    (eq : ∀ᵐ x ∂ν, (radius x).val = ((k:ℝ) * ∑ i, (v i x).val^2 - 1) / (k+1))
    (hc : RayConcavity k (ν.map radius)) (hs : SectionComparison k (ν.map radius))
    (x : Vertices k) (p : Point k) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa k * regularSolidAngle k ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ = ballKappa k * regularSolidAngle k ↔
        p = 0 ∧ ApexRegular x) := by
  have : IsProbabilityMeasure (ν.map radius) := ⟨by rw [Measure.map_apply hr MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩
  exact apex hk (coordinate_mean hk v hv cap radius hr eq) hc hs x p hx

#check log_deriv
#print axioms log_deriv
#check apex_of_caps
#print axioms apex_of_caps
#check support
#check supporting_power
#check apex
#print axioms support
#print axioms supporting_power
#print axioms apex

end PachSelection.ApexSlope
