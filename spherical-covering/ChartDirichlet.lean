module

public import ChartGaussian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

namespace SphericalCovering.ChartGaussian.Dirichlet

open Module MeasureTheory Real Set Metric
open scoped Classical

noncomputable section

variable {n : ℕ} {u a : ℝ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Dir (n : ℕ) := sphere (0 : Vec n) 1

def total (x : Vec n) := ∑ i, x i

def simplex (x : Vec n) := (total x)⁻¹ • x

def spread (x : Vec n) := (n : ℝ) * (∑ i, x i ^ 2) - 1

theorem total_pos (hn : 0 < n) {x : Vec n} (hx : x ∈ positiveCone n) : 0 < total x :=
  Finset.sum_pos (fun i _ => hx i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem simplex_total (hn : 0 < n) {x : Vec n} (hx : x ∈ positiveCone n) :
    total (simplex x) = 1 := by
  simp only [simplex, total, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (total_pos hn hx).ne'

theorem spread_nonneg {x : Vec n} (hx : total x = 1) : 0 ≤ spread x := by
  have h : total x ^ 2 ≤ (n : ℝ) * ∑ i, x i ^ 2 := by
    simpa [total] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  rw [hx, one_pow] at h
  exact sub_nonneg.mpr h

/-- Uniform angular integral in coordinate-sum coordinates, before normalization.
The factor `total⁻ⁿ` converts the norm radius to the sum of coordinates. -/
def angular (F : Vec n → ℝ) : ℝ :=
  ∫ z : Dir n, (if z.val ∈ positiveCone n then (total z.val ^ n)⁻¹ * F (simplex z.val) else 0)
    ∂(volume : Measure (Vec n)).toSphere

def uniform (F : Vec n → ℝ) := ((n - 1).factorial : ℝ) * angular F

private abbrev Radius := Ioi (0 : ℝ)

private def polar (p : Dir n × Radius) : Vec n := p.2.val • p.1.val

private theorem polar_preserving (hn : 0 < n) :
    MeasurePreserving polar ((volume : Measure (Vec n)).toSphere.prod
      (.volumeIoiPow (n - 1))) volume := by
  have : NeZero n := ⟨hn.ne'⟩
  have he := MeasurePreserving.symm (homeomorphUnitSphereProd (Vec n)).toMeasurableEquiv
    (volume : Measure (Vec n)).measurePreserving_homeomorphUnitSphereProd
  have hv : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (Vec n)) → Vec n)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hdim : finrank ℝ (Vec n) = n := by simp [Vec]
  rw [hdim] at he
  convert hv.comp he using 1
  funext p
  exact (homeomorphUnitSphereProd_symm_apply_coe (Vec n) p).symm

private theorem radial_integral (n : ℕ) (f : ℝ → ℝ) :
    (∫ x : Radius, f x.val ∂Measure.volumeIoiPow (n - 1)) =
      ∫ x in Ioi (0 : ℝ), x ^ (n - 1) * f x := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ (n-1)) • f a)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem radial_scale (hn : 0 < n) {x : Vec n} (hx : x ∈ positiveCone n) (f : Vec n → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (n-1) * f (r • x)) =
      (total x ^ n)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (n-1) * f (s • simplex x) := by
  have hp := total_pos hn hx
  have h := integral_comp_mul_left_Ioi (fun r => r ^ (n-1) * f (r • x)) 0 (inv_pos.mpr hp)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have e (s : ℝ) : ((total x)⁻¹ * s) ^ (n-1) * f (((total x)⁻¹ * s) • x) =
      ((total x)⁻¹) ^ (n-1) * (s ^ (n-1) * f (s • simplex x)) := by
    rw [mul_pow, mul_assoc, mul_comm (total x)⁻¹ s, mul_smul]; rfl
  simp only [e, integral_const_mul] at h
  apply mul_left_cancel₀ hp.ne'
  have hpow : (total x)⁻¹ ^ n = (total x)⁻¹ * (total x)⁻¹ ^ (n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [← h, ← mul_assoc, ← inv_pow, hpow, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Lebesgue measure on the open positive cone disintegrates over the probability
simplex with radial Jacobian `s^(n-1)`. -/
theorem disintegrate (hn : 0 < n) {f : Vec n → ℝ} (hf : IntegrableOn f (positiveCone n)) :
    (∫ x in positiveCone n, f x) = angular (fun z => ∫ s in Ioi (0 : ℝ), s ^ (n-1) * f (s • z)) := by
  let g := (positiveCone n).indicator f
  have hg : Integrable g := (integrable_indicator_iff open_positiveCone.measurableSet).mpr hf
  have hp := polar_preserving hn
  have hi := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  have eq : (∫ x, g x) = ∫ p, g (polar p) ∂((volume : Measure (Vec n)).toSphere.prod
      (.volumeIoiPow (n-1))) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
    · rw [hp.map_eq]
    · rw [hp.map_eq]; exact hg.aestronglyMeasurable
  rw [← integral_indicator open_positiveCone.measurableSet, eq,
    integral_prod (fun p => g (polar p)) hi]
  unfold angular
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change (∫ s : Radius, g (s.val • z.val) ∂Measure.volumeIoiPow (n-1)) = _
  rw [radial_integral n (fun r => g (r • z.val))]
  have hs (s : ℝ) (hs : 0 < s) : s • z.val ∈ positiveCone n ↔ z.val ∈ positiveCone n := by
    simp only [positiveCone, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]
  dsimp only
  by_cases hz : z.val ∈ positiveCone n
  · rw [ite_eq_left hz, ← radial_scale hn hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [show g (r • z.val) = f (r • z.val) from indicator_of_mem ((hs r hr).mpr hz) f]
  · rw [ite_eq_right hz]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    rw [show g (r • z.val) = 0 from indicator_of_notMem (mt (hs r hr).mp hz) f, mul_zero]

/-- Radial Gaussian integral in dimension `n`. -/
def radial (n : ℕ) (a : ℝ) := ∫ s in Ioi (0 : ℝ), s ^ (n-1) * exp (-a * s ^ 2 / 2)

theorem radial_eq (hn : 0 < n) (ha : 0 < a) :
    radial n a = (a / 2) ^ (-(n : ℝ) / 2) * (1 / 2) * Gamma (n / 2 : ℝ) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n-1 : ℕ) : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (n-1)]) (show 0 < a / 2 by positivity)
  have e (s : ℝ) : - (a/2) * s ^ (2 : ℝ) = -a * s ^ 2 / 2 := by rw [rpow_two]; ring
  have hq : ((n-1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  simpa only [e, hq, rpow_natCast, radial] using h

theorem radial_pos (hn : 0 < n) (ha : 0 < a) : 0 < radial n a := by
  rw [radial_eq hn ha]
  exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))

theorem radial_succ (hn : 0 < n) (ha : 0 < a) :
    radial (n + 2) a = (n : ℝ) / a * radial n a := by
  rw [radial_eq (by omega) ha, radial_eq hn ha, Nat.cast_add, Nat.cast_ofNat,
    show ((n : ℝ) + 2) / 2 = n / 2 + 1 by ring,
    show -((n : ℝ) + 2) / 2 = -(n : ℝ) / 2 + -1 by ring,
    rpow_add (by positivity), rpow_neg_one, Gamma_add_one (by positivity)]
  field_simp

def risingEight (n : ℕ) : ℝ := n * (n + 2 : ℝ) * (n + 4 : ℝ) * (n + 6 : ℝ)

theorem radial_ratio (hn : 0 < n) (ha : 0 < a) :
    radial (n + 8) a / radial n a = risingEight n * (a ^ 4)⁻¹ := by
  rw [div_eq_iff (radial_pos hn ha).ne', radial_succ (n := n+6) (by omega) ha,
    radial_succ (n := n+4) (by omega) ha, radial_succ (n := n+2) (by omega) ha,
    radial_succ hn ha]
  unfold risingEight
  push_cast
  ring

theorem radial_mul (hn : 0 < n) (ha : 0 < a) {c : ℝ} (hc : 0 < c) :
    radial n (a * c) = radial n a * c ^ (-(n : ℝ) / 2) := by
  rw [radial_eq hn (mul_pos ha hc), radial_eq hn ha, mul_div_right_comm,
    Real.mul_rpow (by positivity) hc.le]
  ring

theorem angular_congr (hn : 0 < n) {F G : Vec n → ℝ}
    (h : ∀ z, total z = 1 → F z = G z) : angular F = angular G := by
  unfold angular
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  split
  · next hz => rw [h _ (simplex_total hn hz)]
  · rfl

theorem angular_mul (c : ℝ) (F : Vec n → ℝ) : angular (fun z => c * F z) = c * angular F := by
  unfold angular
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  split <;> ring

theorem total_smul (s : ℝ) (x : Vec n) : total (s • x) = s * total x := by
  simp [total, Finset.mul_sum]

def monomial (p : Fin n → ℕ) (x : Vec n) := ∏ i, x i ^ p i

private theorem exp_moment (m : ℕ) :
    (∫ s in Ioi (0 : ℝ), s ^ m * exp (-s)) = (m.factorial : ℝ) := by
  rw [← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

theorem cone_monomial (p : Fin n → ℕ) :
    (∫ x in positiveCone n, monomial p x * exp (-total x)) = ∏ i, ((p i).factorial : ℝ) := by
  have hs : positiveCone n = Set.univ.pi (fun _ : Fin n => Ioi (0 : ℝ)) := by
    ext x; simp [positiveCone, Set.mem_pi]
  have h (x : Vec n) : monomial p x * exp (-total x) = ∏ i, x i ^ p i * exp (-x i) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    rfl
  simp_rw [h]
  rw [hs, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun i (s : ℝ) => s ^ p i * exp (-s))]
  simp only [exp_moment]

/-- All simplex monomials from the product exponential law, including normalization. -/
theorem uniform_monomial (hn : 0 < n) (p : Fin n → ℕ) :
    uniform (monomial p) = ((n - 1).factorial : ℝ) * (∏ i, ((p i).factorial : ℝ)) /
      ((n - 1 + ∑ i, p i).factorial : ℝ) := by
  have he := cone_monomial p
  have hi : IntegrableOn (fun x => monomial p x * exp (-total x)) (positiveCone n) := by
    by_contra h
    rw [integral_undef h] at he
    exact (show (0 : ℝ) < ∏ i, ((p i).factorial : ℝ) by
      exact Finset.prod_pos fun _ _ => by positivity).ne he
  rw [disintegrate hn hi] at he
  let m := n - 1 + ∑ i, p i
  have h (z : Vec n) (hz : total z = 1) :
      (∫ s in Ioi (0 : ℝ), s ^ (n-1) * (monomial p (s • z) * exp (-total (s • z)))) =
        (m.factorial : ℝ) * monomial p z := by
    rw [← exp_moment, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, total_smul, hz, mul_one, m, pow_add]
    ring
  rw [angular_congr hn h, angular_mul] at he
  unfold uniform
  rw [← he]
  change _ = _ / (m.factorial : ℝ)
  field_simp

theorem uniform_one (hn : 0 < n) : uniform (fun _ : Vec n => 1) = 1 := by
  have h : monomial (fun _ : Fin n => 0) = fun _ => 1 := by funext x; simp [monomial]
  simpa [h, Nat.factorial_ne_zero] using uniform_monomial hn (fun _ => 0)

theorem uniform_sq (hn : 0 < n) (i : Fin n) :
    uniform (fun x : Vec n => x i ^ 2) = 2 / (n * (n + 1 : ℝ)) := by
  let p : Fin n → ℕ := fun j => if j = i then 2 else 0
  have hp : monomial p = fun x => x i ^ 2 := by
    funext x
    rw [monomial, Finset.prod_eq_single i]
    · simp [p]
    · intro j _ hj; simp [p, hj]
    · simp
  have hprod : (∏ j, ((p j).factorial : ℝ)) = 2 := by
    rw [Finset.prod_eq_single i]
    · norm_num [p, Nat.factorial]
    · intro j _ hj; simp [p, hj]
    · simp
  have hsum : (∑ j, p j) = 2 := by simp [p]
  rw [← hp, uniform_monomial hn, hprod, hsum,
    show n - 1 + 2 = n + 1 by omega, Nat.factorial_succ,
    show n.factorial = n * (n - 1).factorial by
      simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n-1)]
  push_cast
  field_simp

private def weight (F : Vec n → ℝ) (z : Dir n) :=
  if z.val ∈ positiveCone n then (total z.val ^ n)⁻¹ * F (simplex z.val) else 0

private theorem weight_integrable {F : Vec n → ℝ} (h : uniform F ≠ 0) :
    Integrable (weight F) (volume : Measure (Vec n)).toSphere := by
  by_contra hi
  exact h (mul_eq_zero_of_right _ (integral_undef hi))

theorem uniform_spread (hn : 0 < n) : uniform (spread (n := n)) = (n - 1 : ℝ) / (n + 1 : ℝ) := by
  let μ := (volume : Measure (Vec n)).toSphere
  let c := fun _ : Vec n => (1 : ℝ)
  let f := fun (i : Fin n) (x : Vec n) => x i ^ 2
  have hc : Integrable (weight c) μ := weight_integrable (by rw [show uniform c = 1 from uniform_one hn]; norm_num)
  have hf (i : Fin n) : Integrable (weight (f i)) μ := weight_integrable (by
    unfold f; rw [uniform_sq hn]; positivity)
  have e : weight (spread (n := n)) = fun z => (n : ℝ) * (∑ i, weight (f i) z) - weight c z := by
    funext z
    simp only [weight, c, f, spread]
    split <;> simp only [← Finset.mul_sum, Finset.sum_const_zero] <;> ring
  have he : uniform (spread (n := n)) = (n : ℝ) * (∑ i, uniform (f i)) - uniform c := by
    change (↑(n - 1).factorial : ℝ) * (∫ z, weight spread z ∂μ) = _
    rw [e, integral_sub ((integrable_finsetSum Finset.univ (fun i _ => hf i)).const_mul _) hc,
      integral_const_mul, integral_finsetSum _ (fun i _ => hf i)]
    change _ = (n : ℝ) * (∑ i, ((n - 1).factorial : ℝ) * ∫ z, weight (f i) z ∂μ) -
      ((n - 1).factorial : ℝ) * ∫ z, weight c z ∂μ
    rw [← Finset.mul_sum]; ring
  simp only [he, c, f, uniform_sq hn, uniform_one hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Shape coefficient `μ/K'` of the regular form. -/
def shape (n : ℕ) (u : ℝ) := (n - u : ℝ) / ((n - 1 : ℝ) * u)

theorem shape_pos (hn : 1 < n) (hu : 0 < u) (hun : u < n) : 0 < shape n u := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (sub_pos.mpr hun) (mul_pos (sub_pos.mpr h) hu)

theorem regular_simplex (hn : 1 < n) (hu : 0 < u) {z : Vec n} (hz : total z = 1) (s : ℝ) :
    regularForm n u (s • z) = (u / n * (1 + shape n u * spread z)) * s ^ 2 := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hn'' : (n - 1 : ℝ) ≠ 0 := by linarith
  unfold total at hz
  simp only [regularForm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hz, mul_one,
    shape, spread]
  field_simp
  ring

theorem regular_mass (hn : 1 < n) (hu : 0 < u) (hun : u < n) :
    (∫ x in positiveCone n, density (regularForm n u) x) =
      radial n (u / n) * angular (fun z : Vec n => (1 + shape n u * spread z) ^ (-(n : ℝ) / 2)) := by
  have hn0 : 0 < n := by omega
  rw [disintegrate hn0 (regular_integrable hn hu hun).integrableOn, ← angular_mul]
  refine angular_congr hn0 fun z hz => ?_
  have h := shape_pos hn hu hun
  have hv := spread_nonneg hz
  rw [← radial_mul hn0 (by positivity : 0 < u / n) (by positivity)]
  simp only [density, regular_simplex hn hu hz, radial, neg_mul]

private theorem tangent {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : p ≤ 0) :
    y ^ p * (1 + p * (x / y - 1)) ≤ x ^ p := by
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos hy p), ← div_rpow hx.le hy.le,
    Real.rpow_def_of_pos (div_pos hx hy)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hp]

/-- Jensen's denominator bound at the exact regular parameter. -/
theorem mass_lower (hn : 1 < n) (hu : 0 < u) (hun : u < n) :
    radial n (u / n) * (1 + (n - u : ℝ) / ((n + 1 : ℝ) * u)) ^ (-(n : ℝ) / 2) ≤
      ((n-1).factorial : ℝ) * (∫ x in positiveCone n, density (regularForm n u) x) := by
  have hn0 : 0 < n := by omega
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hc := shape_pos hn hu hun
  let c := shape n u
  let p := -(n : ℝ) / 2
  let m := (n - 1 : ℝ) / (n + 1 : ℝ)
  let y := 1 + c * m
  have hy : 0 < y := by
    have hm : 0 < m := div_pos (sub_pos.mpr hn') (by positivity)
    unfold y c; positivity
  have ey : 1 + (n - u : ℝ) / ((n + 1 : ℝ) * u) = y := by
    have hne := (sub_pos.mpr hn').ne'
    unfold y c m shape
    field_simp
  let f := fun z : Vec n => (1 + c * spread z) ^ p
  let μ := (volume : Measure (Vec n)).toSphere
  let one := fun _ : Vec n => (1 : ℝ)
  have hc' : uniform one = 1 := uniform_one hn0
  have hv : uniform (spread (n := n)) = m := uniform_spread hn0
  have hi : Integrable (weight one) μ := weight_integrable (hc'.trans_ne one_ne_zero)
  have hj : Integrable (weight (spread (n := n))) μ :=
    weight_integrable (hv.trans_ne (div_pos (sub_pos.mpr hn') (by positivity)).ne')
  have hf : Integrable (weight f) μ := by
    apply weight_integrable
    have H := density_mass_pos (regular_integrable hn hu hun)
    rw [regular_mass hn hu hun] at H
    exact mul_ne_zero (by positivity) (right_ne_zero_of_mul H.ne')
  let B := y ^ p * p * c / y
  let A := y ^ p - B * m
  have ht (z : Dir n) : A * weight one z + B * weight spread z ≤ weight f z := by
    unfold weight
    split
    · next hz =>
      have hz' := spread_nonneg (simplex_total hn0 hz)
      have ht := tangent (show 0 < 1 + c * spread (simplex z.val) by unfold c; positivity)
        hy (show p ≤ 0 by unfold p; linarith)
      have eq (v : ℝ) : A + B * v = y ^ p * (1 + p * ((1 + c * v) / y - 1)) := by
        unfold A B
        field_simp
        unfold y
        ring
      have hpos := total_pos hn0 hz
      rw [← eq] at ht
      unfold f one
      linarith only [mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (pow_nonneg hpos.le n))]
    · simp
  have h := integral_mono ((hi.const_mul A).add (hj.const_mul B)) hf ht
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul A) (hj.const_mul B), integral_const_mul, integral_const_mul] at h
  have h' : A * uniform one + B * uniform (spread (n := n)) ≤ uniform f := by
    unfold uniform
    rw [mul_left_comm A, mul_left_comm B, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [hc', hv, show A * 1 + B * m = y ^ p by unfold A; ring] at h'
  rw [ey, regular_mass hn hu hun, mul_left_comm ((n-1).factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left h' (radial_pos hn0 (by positivity)).le

def kernel (n : ℕ) (X : ℝ) :=
  ∫ θ in (0 : ℝ)..1, θ ^ 3 / 6 * (1 + θ * X) ^ (-((n : ℝ) / 2 + 4))

private theorem radial_kernel (ha : 0 < a) {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    (∫ s in Ioi (0 : ℝ), s ^ (n + 8 - 1) *
      ∫ t in (0 : ℝ)..1, (1-t)^3 / 6 * exp (-(a * (1 + (1-t) * X)) * s^2 / 2)) =
      radial (n+8) a * kernel n X := by
  let k := n + 8 - 1
  let F := fun s t : ℝ => s ^ k * ((1-t)^3 / 6 * exp (-(a * (1 + (1-t) * X)) * s^2 / 2))
  have hbase : IntegrableOn (fun s : ℝ => s ^ k * exp (-a * s^2 / 2)) (Ioi 0) := by
    by_contra h
    exact (radial_pos (n := n+8) (by omega) ha).ne' (integral_undef h)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    apply (hbase.comp_fst (volume.restrict (Ioc 0 1 : Set ℝ))).mono'
      (Continuous.aestronglyMeasurable (by unfold F Function.uncurry; fun_prop))
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    rcases p with ⟨s,t⟩
    obtain ⟨hs, ht⟩ := hp
    change 0 < s at hs
    change 0 < t ∧ t ≤ 1 at ht
    have ht' := sub_nonneg.mpr ht.2
    have hw := pow_le_one₀ ht' (sub_le_self 1 ht.1.le) (n := 3)
    change ‖F s t‖ ≤ s ^ k * exp (-a * s^2 / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F s t by unfold F; positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ s ^ k)
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hw])).trans ?_
    rw [Real.exp_le_exp]
    linarith only [show 0 ≤ a * ((1 - t) * X) * s ^ 2 by positivity]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  rw [integral_integral_swap (f := F) hi]
  let g := fun t : ℝ => t ^ 3 / 6 * (1 + t * X) ^ (-((n : ℝ)/2 + 4))
  have hk : kernel n X = ∫ t in Ioc (0 : ℝ) 1, g (1-t) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero]
    rfl
  rw [hk, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hc : 0 < 1 + (1-t) * X := by have := sub_nonneg.mpr ht.2; positivity
  have eq (s : ℝ) : F s t =
      (1-t)^3 / 6 * (s ^ k * exp (-(a * (1 + (1-t) * X)) * s^2 / 2)) := by
    unfold F; ring
  simp only [eq, integral_const_mul]
  change (1-t)^3 / 6 * radial (n+8) (a * (1 + (1-t) * X)) = _
  rw [radial_mul (by omega) ha hc, show -((n+8 : ℕ) : ℝ) / 2 = -((n : ℝ)/2 + 4) by
    push_cast; ring]
  unfold g; ring

variable {γ : ℝ}

/-- The polynomial lower form extends continuously across `total x = 0`. -/
def lower (a γ : ℝ) (x : Vec n) (t : ℝ) :=
  a * (total x ^ 2 + (1 - t) * γ * ((n : ℝ) * ∑ i, x i ^ 2 - total x ^ 2))

theorem lower_continuous (a γ : ℝ) :
    Continuous (Function.uncurry (lower (n := n) a γ)) := by
  unfold Function.uncurry lower total; fun_prop

theorem lower_coercive (ha : 0 < a) (hγ : 0 ≤ γ) (x : Vec n) (hx : x ∈ positiveCone n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a * (∑ i, x i ^ 2) ≤ lower a γ x t := by
  have h : total x ^ 2 ≤ (n : ℝ) * ∑ i, x i ^ 2 := by
    simpa [total] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => (hx i).le)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hγ)
        (sub_nonneg.mpr h)))) ha.le

theorem lower_simplex (a γ : ℝ) {z : Vec n} (hz : total z = 1) (s t : ℝ) :
    lower a γ (s • z) t = (a * (1 + (1-t) * (γ * spread z))) * s ^ 2 := by
  simp only [lower, total_smul, hz, mul_one, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, spread]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis (Fin n) ℝ E)

theorem V_smul (u s : ℝ) (z : Vec n) : V b u (s • z) = s ^ 2 * V b u z := by
  have eq (i j : Fin n) : Y b u i j * (s * z i * (s * z j)) =
      s ^ 2 * (Y b u i j * (z i * z j)) := by ring
  simp only [V, Pi.smul_apply, smul_eq_mul, eq, ← Finset.mul_sum, mul_div_assoc]

theorem fourth_mass (hn : 0 < n) (ha : 0 < a) (hγ : 0 ≤ γ) (u : ℝ) :
    (∫ x in positiveCone n, fourth b u (lower a γ) x) =
      radial (n+8) a * angular (fun z => V b u z ^ 4 * kernel n (γ * spread z)) := by
  have hi := fourth_integrable b u (lower_continuous a γ) ha (lower_coercive ha hγ)
  rw [disintegrate hn hi, ← angular_mul]
  refine angular_congr hn fun z hz => ?_
  rw [mul_left_comm, ← radial_kernel ha (mul_nonneg hγ (spread_nonneg hz)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [fourth, V_smul, lower_simplex a γ hz, neg_mul, mul_pow, ← pow_mul]
  rw [show n + 8 - 1 = n - 1 + 8 by omega, pow_add]
  ring

theorem lower_le_signed (hn : 1 < n) (hu : 0 < u) (ha : 0 < a) (ha' : a ≤ u / n)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ shape n u) {r : ℝ} (hr : a ≤ cos r ^ 2) (hs : SignedCondition b r)
    (x : Vec n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    lower a γ x t ≤ (1 - t) * regularForm n u x + t * basisForm b x := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 := (sub_pos.mpr hn').ne'
  let d := (n : ℝ) * (∑ i, x i ^ 2) - total x ^ 2
  have hd : 0 ≤ d := by
    apply sub_nonneg.mpr
    simpa [total] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  have e : regularForm n u x = u / n * (total x ^ 2 + shape n u * d) := by
    unfold regularForm shape d total
    field_simp
    ring
  have h1 : a * (total x ^ 2 + γ * d) ≤ regularForm n u x := by
    rw [e]
    exact mul_le_mul ha' (add_le_add_right (mul_le_mul_of_nonneg_right hγ' hd) _)
      (by positivity) (ha.le.trans ha')
  have h2 : a * total x ^ 2 ≤ basisForm b x :=
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans (hs x)
  change a * (total x ^ 2 + (1-t) * γ * d) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h2 ht.1]

theorem kernel_nonneg (n : ℕ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ kernel n X := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have := ht.1
  positivity

theorem angular_fourth_nonneg (hn : 0 < n) (hγ : 0 ≤ γ) (u : ℝ) :
    0 ≤ angular (fun z => V b u z ^ 4 * kernel n (γ * spread z)) := by
  apply integral_nonneg
  intro z
  dsimp only
  split
  · next hz =>
    have := total_pos hn hz
    have := kernel_nonneg n (mul_nonneg hγ (spread_nonneg (simplex_total hn hz)))
    positivity
  · exact le_rfl

variable [FiniteDimensional ℝ E]

/-- Signed fourth-order estimate with radial rate `(u/n) * q` and the exact
regular parameter in Jensen's denominator. -/
theorem signed_fourth_bound (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hr : u / n * q ≤ cos r ^ 2)
    (hs : SignedCondition b r) (hγ : 0 ≤ γ) (hγ' : γ ≤ shape n u) :
    mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 ≤
      epsilon b u ^ 2 * risingEight n * ((n : ℝ) / u) ^ 4 *
        (1 + (n - u : ℝ) / ((n + 1 : ℝ) * u)) ^ ((n : ℝ) / 2) *
        q ^ (-((n : ℝ) / 2 + 4)) *
        uniform (fun z => V b u z ^ 4 * kernel n (γ * spread z)) := by
  have hn0 : 0 < n := by omega
  have hu0 := zero_lt_one.trans_le hu
  have ha : 0 < u / n := by positivity
  have hq0 := mul_pos ha hq
  have h := fourth_comparison b hn hu hun hparam hb he (lower_continuous _ _) hq0
    (lower_coercive hq0 hγ) (fun x _ => lower_le_signed b hn hu0 hq0
      (mul_le_of_le_one_right ha.le hq') hγ hγ' hr hs x)
  refine h.trans ?_
  have hp := radial_pos hn0 ha
  have h8 := radial_pos (n := n + 8) (by omega) ha
  let y := 1 + (n - u : ℝ) / ((n + 1 : ℝ) * u)
  have hy : 0 < y := by unfold y; have := sub_pos.mpr hun; positivity
  have hm := density_mass_pos (regular_integrable hn hu0 hun)
  have hj := mass_lower hn hu0 hun
  rw [fourth_mass b hn0 hq0 hγ, radial_mul (by omega) ha hq,
    show -((n+8 : ℕ) : ℝ) / 2 = -((n : ℝ)/2 + 4) by push_cast; ring]
  have H := angular_fourth_nonneg b hn0 hγ u
  have hr8 := radial_ratio hn0 ha
  rw [← inv_pow, inv_div] at hr8
  rw [mul_assoc (epsilon b u ^ 2) (risingEight n), ← hr8]
  have heq : y ^ (-(n : ℝ) / 2) = (y ^ ((n : ℝ) / 2))⁻¹ := by rw [neg_div, rpow_neg hy.le]
  rw [heq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hj
  unfold uniform
  rw [div_le_iff₀ hm]
  have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ epsilon b u ^ 2 * radial (n+8) (u/n) *
    q ^ (-((n : ℝ) / 2 + 4)) * angular (fun z => V b u z ^ 4 * kernel n (γ * spread z)) by positivity)
  apply le_of_mul_le_mul_left _ hp
  unfold y at hmul
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc (radial n (u/n)), ← mul_assoc (radial n (u/n)),
      ← mul_assoc (radial n (u/n)), mul_left_comm (radial n (u/n)), mul_div_cancel₀ _ hp.ne']
  linarith only [hmul]

/-- The band form in (chart:dirichlet): `u` is `K'`, `U` is the upper bound
`u⁺`, and `l` is the lower bound on the cap parameter. -/
theorem band_fourth_bound (hn : 1 < n) (hu : 1 ≤ u) (hparam : u = parameter b)
    (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {l U δ r : ℝ} (hs : SignedCondition b r)
    (hl : l ≤ capParameter n r) (hU : u ≤ U) (hUn : U < n)
    (hδ : 0 ≤ δ) (hδl : n * δ < l) (hgap : u ≤ capParameter n r + n * δ) :
    mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 ≤
      epsilon b u ^ 2 * risingEight n * ((n : ℝ) / l) ^ 4 *
        (1 + (n - l : ℝ) / ((n + 1 : ℝ) * l)) ^ ((n : ℝ) / 2) *
        (1 - n * δ / l) ^ (-((n : ℝ) / 2 + 4)) *
        uniform (fun z => V b u z ^ 4 * kernel n (shape n U * spread z)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < l := lt_of_le_of_lt (by positivity) hδl
  have hu0 := zero_lt_one.trans_le hu
  have hU0 := hu0.trans_le hU
  have hun := hU.trans_lt hUn
  have hlu : l ≤ u := hl.trans (hparam.symm ▸ (parameter_bounds b hn hb hs).1)
  have hq : 0 < 1 - n * δ / l := sub_pos.mpr ((div_lt_one hl0).mpr hδl)
  have hr : u / n * (1 - n * δ / l) ≤ cos r ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0, mul_comm (cos r ^ 2)]
    change _ ≤ capParameter n r
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hgap hl0.le,
      mul_le_mul_of_nonneg_right hlu (show 0 ≤ (n : ℝ) * δ by positivity)]
  have hg := shape_pos hn hU0 hUn
  have hgu : shape n U ≤ shape n u := by
    have hp := sub_pos.mpr hn'
    unfold shape
    gcongr
  refine (signed_fourth_bound b hn hu hun hparam hb he hq (sub_le_self _ (by positivity))
    hr hs hg.le hgu).trans ?_
  have hnn : 0 ≤ uniform (fun z => V b u z ^ 4 * kernel n (shape n U * spread z)) :=
    mul_nonneg (by positivity) (angular_fourth_nonneg b (by omega) hg.le u)
  have hr8 : 0 ≤ risingEight n := by unfold risingEight; positivity
  have hnu := sub_pos.mpr hun
  have hnl := sub_pos.mpr (hlu.trans_lt hun)
  gcongr

end

end SphericalCovering.ChartGaussian.Dirichlet
