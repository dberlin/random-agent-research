module

public import LocalWitness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace SphericalCovering

open MeasureTheory Module Finset Real
open scoped RealInnerProductSpace

noncomputable section

namespace ChartGaussian

def remainder (w : ℝ) := w^4 * ∫ t in (0 : ℝ)..1, (1-t)^3 / 6 * exp (t*w)

theorem exp_taylor (w : ℝ) :
    exp w = 1 + w + w^2 / 2 + w^3 / 6 + remainder w := by
  unfold remainder
  rw [← intervalIntegral.integral_const_mul]
  let F := fun t : ℝ => exp (t*w) *
    (1 + (1-t)*w + ((1-t)*w)^2/2 + ((1-t)*w)^3/6)
  have hd (t : ℝ) : HasDerivAt F (w^4 * ((1-t)^3/6 * exp (t*w))) t := by
    have h := ((hasDerivAt_id' t).const_sub 1).mul_const w
    convert ((hasDerivAt_id' t).mul_const w).exp.mul
      ((((hasDerivAt_const t (1 : ℝ)).add h).add ((h.pow 2).div_const 2)).add
        ((h.pow 3).div_const 6)) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

theorem remainder_nonneg (w : ℝ) : 0 ≤ remainder w := by
  apply mul_nonneg (by positivity : 0 ≤ w^4)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h := sub_nonneg.mpr ht.2
  positivity

/-- The tangent construction also works at zero, without dividing by the parameter. -/
def g (a : ℝ) := ∫ t in (0 : ℝ)..1, (1-t) * exp (t*(-a))

def tangentQ (a : ℝ) := ∫ t in (0 : ℝ)..1, t * ((1-t) * exp (t*(-a)))

def tangentP (a : ℝ) := g a + a * tangentQ a

private theorem exp_linear (w : ℝ) : exp w = 1 + w + w^2 * g (-w) := by
  unfold g
  rw [neg_neg, ← intervalIntegral.integral_const_mul]
  let F := fun t : ℝ => exp (t*w) * (1 + (1-t)*w)
  have hd (t : ℝ) : HasDerivAt F (w^2 * ((1-t) * exp (t*w))) t := by
    convert ((hasDerivAt_id' t).mul_const w).exp.mul
      ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id' t).const_sub 1).mul_const w)) using 1
    simp only [Pi.add_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

theorem tangent_values {a : ℝ} (ha : a ≠ 0) :
    g a = (exp (-a) - 1 + a) / a^2 ∧
    tangentQ a = (a - 2 + (a+2)*exp (-a)) / a^3 := by
  constructor
  · have h := exp_linear (-a)
    rw [neg_neg] at h
    apply (eq_div_iff (pow_ne_zero 2 ha)).mpr
    linarith
  apply (eq_div_iff (pow_ne_zero 3 ha)).mpr
  unfold tangentQ
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  let F := fun t : ℝ => exp (t*(-a)) * (a^2 * (t^2-t) + a * (2*t-1) + 2)
  have hd (t : ℝ) : HasDerivAt F (a^3 * (t * ((1-t) * exp (t*(-a))))) t := by
    have h := hasDerivAt_id' t
    convert (h.mul_const (-a)).exp.mul
      (((((h.pow 2).sub h).const_mul (a^2)).add
        (((h.const_mul 2).sub_const 1).const_mul a)).add_const 2) using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]
  ring

theorem tangent_zero : tangentP 0 = 1 / 2 ∧ tangentQ 0 = 1 / 6 := by
  have h₁ (t : ℝ) : HasDerivAt (fun t : ℝ => t - t^2/2) (1-t) t := by
    have h := hasDerivAt_id' t
    convert h.sub ((h.pow 2).div_const 2) using 1
    ring
  have h₂ (t : ℝ) : HasDerivAt (fun t : ℝ => t^2/2 - t^3/3) (t*(1-t)) t := by
    have h := hasDerivAt_id' t
    convert ((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3) using 1
    ring
  simp only [tangentP, tangentQ, g, neg_zero, mul_zero, exp_zero, mul_one, zero_mul, add_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₁ t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₂ t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem tangent_minorant (a w : ℝ) :
    1 + w + tangentP a * w^2 + tangentQ a * w^3 ≤ exp w := by
  have h : g a + (w+a)*tangentQ a ≤ g (-w) := by
    unfold g tangentQ
    rw [neg_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(w+a)))
      (mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos (t*(-a))).le)
    rw [mul_assoc _ _ (exp _), ← exp_add, show t*(-a) + t*(w+a) = t*w by ring] at h₁
    linarith
  rw [exp_linear w, tangentP]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg w)]

variable {n : ℕ} {u : ℝ}

def mean (u : ℝ) (s : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :=
  (∫ x in s, f x * density (regularForm n u) x) /
    (∫ x in s, density (regularForm n u) x)

theorem single_mass_pos (hn : 1 < n) (hu : 0 < u) (hun : u < n) :
    0 < ∫ x in singleCone n, density (regularForm n u) x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := density (regularForm n u))
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    (regular_integrable hn hu hun).integrableOn).mpr
  have hs : Function.support (density (regularForm n u)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hs, Set.univ_inter]
  let i : Fin n := ⟨0, by omega⟩
  have ho : IsOpen (freedCone i ∩ {x | x i < 0}) :=
    (open_freedCone i).inter (isOpen_lt (continuous_apply i) continuous_const)
  refine lt_of_lt_of_le (ho.measure_pos volume ⟨fun j => if j = i then -1 else 1,
    fun j hj => by simp [hj], by simp⟩) (measure_mono ?_)
  exact fun x hx => ⟨i, le_of_lt hx.2, fun j hj => by_contra fun h => hj.not_gt (hx.1 j h)⟩

/-- A Gaussian with half the decay absorbs arbitrary powers of a quadratic bound. -/
theorem power_integrable {Q : (Fin n → ℝ) → ℝ} (hcQ : Continuous Q)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ x, c * (∑ i, x i ^ 2) ≤ Q x)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * ∑ i, x i ^ 2) (k : ℕ) :
    Integrable (fun x => f x ^ k * density Q x) := by
  have hi : Integrable (density (fun x => Q x / 2)) :=
    density_integrable (hcQ.div_const 2) (half_pos hc) (fun x => by linarith only [hQ x])
  let D := 4*C / c
  have hD : 0 ≤ D := div_nonneg (by positivity) hc.le
  have hm : Continuous (fun x => f x ^ k * density Q x) := by unfold density; fun_prop
  refine (hi.const_mul (D^k * (k.factorial : ℝ))).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖f x ^ k * exp (-Q x / 2)‖ ≤ D^k * k.factorial * exp (-(Q x/2)/2)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  have hpos : 0 ≤ Q x / 4 := div_nonneg
    ((mul_nonneg hc.le (sum_nonneg fun _ _ => sq_nonneg _)).trans (hQ x)) (by norm_num)
  have h₁ : |f x| ≤ D * (Q x / 4) := by
    apply (hb x).trans
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left (hQ x) hC]
  have h₂ := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp _ hpos k)
  calc
    _ ≤ (D * (Q x/4))^k * exp (-Q x/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h₁ k) (exp_pos _).le
    _ ≤ D^k * (exp (Q x/4) * k.factorial) * exp (-Q x/2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (exp_pos _).le
    _ = _ := by
      rw [show -(Q x/2)/2 = Q x/4 + -Q x/2 by ring, exp_add]
      ring

theorem regular_coercive (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * (∑ i, x i ^ 2) ≤ regularForm n u x := by
  let a := (u-1) / (n-1 : ℝ)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hn'.le)
  have hc : 0 < 1-a := sub_pos.mpr ((div_lt_one (sub_pos.mpr hn')).mpr (by linarith))
  exact ⟨1-a, hc, fun _ => le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E)

/-- The reference parameter `K'` is `n` times the squared norm of the centroid. -/
def parameter := basisForm b (fun _ => 1) / n

def Y (u : ℝ) (i j : Fin n) :=
  (if i = j then 1 else (u-1)/(n-1 : ℝ)) - ⟪b i, b j⟫

/-- Half the Frobenius square counts each unordered pair once for unit sites. -/
def epsilon (u : ℝ) := √((∑ i, ∑ j, Y b u i j ^ 2) / 2)

def V (u : ℝ) (x : Fin n → ℝ) :=
  (∑ i, ∑ j, Y b u i j * (x i * x j)) / (2 * epsilon b u)

theorem epsilon_zero_iff : epsilon b u = 0 ↔ RegularChamber b u := by
  have h (i : Fin n) : 0 ≤ ∑ j, Y b u i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [epsilon, Real.sqrt_eq_zero (div_nonneg (sum_nonneg fun i _ => h i) (by norm_num)),
    div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  constructor
  · intro hz i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hz i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ j)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm
  · intro hr
    unfold RegularChamber at hr
    simp [Y, hr]

theorem price_of_epsilon_zero (h : epsilon b u = 0) :
    price (basisForm b) = regularPrice n u := by
  rw [((epsilon_zero_iff b).mp h).form_eq]
  rfl

theorem form_difference (u : ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, Y b u i j * (x i * x j)) = regularForm n u x - basisForm b x := by
  let a := (u-1)/(n-1 : ℝ)
  have he (i j : Fin n) :
      Y b u i j * (x i * x j) =
        x i * (x j * ((if j = i then 1-a else 0) + a)) - x i * (x j * ⟪b i, b j⟫) := by
    by_cases hij : i = j
    · simp [hij, Y]; ring
    · simp [hij, Ne.symm hij, Y, a]; ring
  rw [basisForm, Basis.equivFun_symm_apply, siteGram_sum]
  simp only [he, sum_sub_distrib]
  congr 1
  simp only [regularForm, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true, ← Finset.sum_mul, ← mul_assoc, ← sq]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold a
  ring

theorem Y_sum (hn : 1 < n) (hu : u = parameter b) : (∑ i, ∑ j, Y b u i j) = 0 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (n : ℝ) ≠ 0 := by linarith
  have he := form_difference b u (fun _ => 1)
  simp [regularForm] at he
  rw [he]
  rw [parameter] at hu
  rw [hu]
  field_simp
  ring

theorem tilt (he : 0 < epsilon b u) (x : Fin n → ℝ) :
    exp (epsilon b u * V b u x) * density (regularForm n u) x = density (basisForm b) x := by
  rw [density, density, ← exp_add, V, form_difference]
  congr 1
  field_simp
  ring

theorem pair_bound (i j : Fin n) (x : Fin n → ℝ) :
    |x i * x j| ≤ ∑ k, x k ^ 2 := by
  have h (l : Fin n) : x l ^ 2 ≤ ∑ k, x k ^ 2 :=
    single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)
  exact abs_le.mpr ⟨by nlinarith only [h i, h j, sq_nonneg (x i + x j)],
    by nlinarith only [h i, h j, sq_nonneg (x i - x j)]⟩

theorem weighted_moment_integrable (u : ℝ) {Q : (Fin n → ℝ) → ℝ} (hcQ : Continuous Q)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ x, c * (∑ i, x i ^ 2) ≤ Q x) (k : ℕ) :
    Integrable (fun x => V b u x ^ k * density Q x) := by
  let C := ∑ i, ∑ j, |Y b u i j|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have he : 0 ≤ epsilon b u := Real.sqrt_nonneg _
  apply power_integrable hcQ hc hQ (C := C / (2 * epsilon b u))
    (by unfold V; fun_prop) (by positivity) _ k
  intro x
  rw [V, abs_div, abs_of_nonneg (show 0 ≤ 2 * epsilon b u by positivity), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [C, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (pair_bound i j x) (abs_nonneg _)

theorem moment_integrable (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (k : ℕ) :
    Integrable (fun x => V b u x ^ k * density (regularForm n u) x) := by
  obtain ⟨c, hc, hQ⟩ := regular_coercive hn hu hun
  exact weighted_moment_integrable b u (by unfold regularForm; fun_prop) hc hQ k

private theorem pair_integral_eq {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    (∫ x in s, x i * x j * density (regularForm n u) x) =
      ∫ x in s, x k * x l * density (regularForm n u) x := by
  let τ := Equiv.swap i k
  have hτ : τ j ≠ k := by simpa [τ] using τ.injective.ne hij.symm
  let σ := τ.trans (Equiv.swap (τ j) l)
  have hi : σ i = k := by
    change Equiv.swap (τ j) l (Equiv.swap i k i) = k
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτ.symm hkl]
  have hj : σ j = l := Equiv.swap_apply_left _ _
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have ht (x : Fin n → ℝ) (r : Fin n) : T x r = x (σ r) := by
    simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have he : T ⁻¹' s = s := by
    ext x
    rw [Set.mem_preimage, show T x = fun i => x (σ i) from funext (ht x)]
    exact hs σ x
  have hq (x : Fin n → ℝ) : regularForm n u (T x) = regularForm n u x := by
    simp only [regularForm, ht, Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp σ x]
  have hp : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  rw [← hp.setIntegral_preimage_emb T.measurableEmbedding
    (fun x => x i * x j * density (regularForm n u) x) s, he]
  simp only [density, hq, ht, hi, hj]

theorem mean_V_zero (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (hparam : u = parameter b)
    (hb : ∀ i, ‖b i‖ = 1) {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s) :
    mean u s (V b u) = 0 := by
  let f := fun (i j : Fin n) (x : Fin n → ℝ) => x i * x j * density (regularForm n u) x
  have hf (i j : Fin n) : IntegrableOn (f i j) s := by
    obtain ⟨c, hc, hQ⟩ := regular_coercive hn hu hun
    have h := power_integrable (by unfold regularForm; fun_prop) hc hQ (f := fun x => x i * x j)
      (by fun_prop) zero_le_one (fun x => by simpa using pair_bound i j x) 1
    simpa [f] using h.integrableOn (s := s)
  let k : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨1, by omega⟩
  have hkl : k ≠ l := by simp [k, l]
  have he (i j : Fin n) :
      (∫ x in s, Y b u i j * f i j x) = Y b u i j * ∫ x in s, f k l x := by
    rw [integral_const_mul]
    by_cases hij : i = j
    · simp [hij, Y, hb]
    · rw [show (∫ x in s, f i j x) = ∫ x in s, f k l x from pair_integral_eq hs hij hkl]
  have hv (x : Fin n → ℝ) :
      V b u x * density (regularForm n u) x =
        (∑ i, ∑ j, Y b u i j * f i j x) / (2 * epsilon b u) := by
    simp only [V, div_mul_eq_mul_div, sum_mul, mul_assoc, f]
  have hi (i j : Fin n) := (hf i j).const_mul (Y b u i j)
  unfold mean
  simp_rw [hv]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  simp only [← sum_mul, Y_sum b hn hparam, zero_mul, zero_div]

theorem positive_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (fun i => x (σ i)) ∈ positiveCone n ↔ x ∈ positiveCone n :=
  (σ.surjective.forall (p := fun i => 0 < x i)).symm

theorem single_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (fun i => x (σ i)) ∈ singleCone n ↔ x ∈ singleCone n := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨σ i, hi, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact congrArg σ (hu k hj)
  · rintro ⟨i, hi, hu⟩
    obtain ⟨k, rfl⟩ := σ.surjective i
    exact ⟨k, hi, fun j hj => σ.injective (hu (σ j) hj)⟩

def W (u : ℝ) (x : Fin n → ℝ) := epsilon b u * V b u x

def moment (u : ℝ) (s : Set (Fin n → ℝ)) (k : ℕ) := mean u s (fun x => V b u x ^ k)

private def cubic (p q w : ℝ) := 1 + w + p*w^2 + q*w^3

private theorem integrate_cubic (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    {s : Set (Fin n → ℝ)} (hm : 0 < ∫ x in s, density (regularForm n u) x)
    (hz : mean u s (V b u) = 0) (p q : ℝ) :
    Integrable (fun x => cubic p q (W b u x) * density (regularForm n u) x) ∧
    mean u s (fun x => cubic p q (W b u x)) =
      1 + p * epsilon b u ^ 2 * moment b u s 2 + q * epsilon b u ^ 3 * moment b u s 3 := by
  let d := density (regularForm n u)
  let e := epsilon b u
  have h₀ := regular_integrable hn (zero_lt_one.trans_le hu) hun
  have h₁ : Integrable (fun x => V b u x * d x) := by
    simpa [d] using moment_integrable b hn hu hun 1
  have h₂ := (moment_integrable b hn hu hun 2).const_mul (p*e^2)
  have h₃ := (moment_integrable b hn hu hun 3).const_mul (q*e^3)
  have he (x : Fin n → ℝ) :
      cubic p q (W b u x) * d x =
        d x + e * (V b u x * d x) + p*e^2 * (V b u x ^ 2 * d x) +
          q*e^3 * (V b u x ^ 3 * d x) := by
    unfold cubic W e
    ring
  have hi : Integrable (fun x => d x + e * (V b u x * d x)) := h₀.add (h₁.const_mul e)
  have hij : Integrable (fun x => d x + e * (V b u x * d x) + p*e^2 * (V b u x ^ 2 * d x)) :=
    hi.add h₂
  constructor
  · change Integrable (fun x => cubic p q (W b u x) * d x)
    simp_rw [he]
    exact hij.add h₃
  · change (∫ x in s, cubic p q (W b u x) * d x) / (∫ x in s, d x) = _
    simp_rw [he]
    rw [integral_add hij.integrableOn h₃.integrableOn,
      integral_add hi.integrableOn h₂.integrableOn,
      integral_add h₀.integrableOn (h₁.const_mul e).integrableOn]
    simp only [integral_const_mul, add_div, mul_div_assoc, div_self hm.ne', d, e, moment, mean]
    unfold mean at hz
    rw [hz]
    ring

theorem gaussian_ratio (he : 0 < epsilon b u) :
    (price (basisForm b) - n) / (regularPrice n u - n) =
      mean u (singleCone n) (fun x => exp (W b u x)) /
        mean u (positiveCone n) (fun x => exp (W b u x)) := by
  simp only [price, regularPrice, add_sub_cancel_left, mean, W, tilt b he]
  rw [div_div_div_comm]

/-- The raw fourth moment is weighted before any signed expansion in entries of `Y`. -/
def fourth (u : ℝ) (H : (Fin n → ℝ) → ℝ → ℝ) (x : Fin n → ℝ) :=
  V b u x ^ 4 * ∫ t in (0 : ℝ)..1, (1-t)^3 / 6 * exp (-H x t / 2)

theorem remainder_le_fourth (he : 0 < epsilon b u) (x : Fin n → ℝ)
    {H : (Fin n → ℝ) → ℝ → ℝ} (hH : Continuous (H x))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H x t ≤ (1-t)*regularForm n u x + t*basisForm b x) :
    remainder (W b u x) * density (regularForm n u) x ≤
      epsilon b u ^ 4 * fourth b u H x := by
  have hw : W b u x = (regularForm n u x - basisForm b x) / 2 := by
    rw [W, V, form_difference]
    field_simp
  rw [remainder, fourth, mul_assoc, ← intervalIntegral.integral_mul_const, ← mul_assoc,
    ← mul_pow, ← W]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  rw [density, mul_assoc, ← exp_add, hw]
  have ht' := sub_nonneg.mpr ht.2
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hle t ht])) (by positivity)

theorem fourth_integrable (u : ℝ) {H : (Fin n → ℝ) → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ positiveCone n, ∀ t ∈ Set.Icc (0 : ℝ) 1, c * (∑ i, x i ^ 2) ≤ H x t) :
    IntegrableOn (fourth b u H) (positiveCone n) := by
  let Q := fun x : Fin n → ℝ => c * ∑ i, x i ^ 2
  have hi := weighted_moment_integrable b u (Q := Q) (by unfold Q; fun_prop) hc
    (fun _ => le_rfl) 4
  have hm : StronglyMeasurable (fourth b u H) := by
    have h : Continuous (fun z : (Fin n → ℝ) × ℝ =>
        (1-z.2)^3 / 6 * exp (-Function.uncurry H z / 2)) := by fun_prop
    unfold fourth
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (show Continuous (fun x => V b u x ^ 4) by unfold V; fun_prop).stronglyMeasurable.mul
      h.stronglyMeasurable.integral_prod_right'
  apply hi.integrableOn.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with x hx
  have hcont : Continuous (H x) := hH.comp (continuous_const.prodMk continuous_id)
  have hnn : 0 ≤ fourth b u H x := by
    apply mul_nonneg (by positivity : 0 ≤ V b u x ^ 4)
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    have ht' := sub_nonneg.mpr ht.2
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, fourth]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, density Q x := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      have hpow := pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) (n := 3)
      refine (mul_le_of_le_one_left (exp_pos _).le (by linarith only [hpow])).trans ?_
      rw [density, exp_le_exp]
      unfold Q
      linarith only [hl x hx t ht]
    _ = _ := by simp

variable [FiniteDimensional ℝ E]

theorem remainder_integrable (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u) :
    Integrable (fun x => remainder (W b u x) * density (regularForm n u) x) := by
  have hm := density_mass_pos (regular_integrable hn (zero_lt_one.trans_le hu) hun)
  have hz := mean_V_zero b hn hu hun hparam hb positive_perm
  have hi := (integrate_cubic b hn hu hun hm hz (1/2) (1/6)).1
  have h (x : Fin n → ℝ) :
      remainder (W b u x) * density (regularForm n u) x =
        density (basisForm b) x - cubic (1/2) (1/6) (W b u x) * density (regularForm n u) x := by
    rw [← tilt b he, ← W, exp_taylor]
    unfold cubic
    ring
  simp_rw [h]
  exact (basis_integrable b).sub hi

theorem integrated_taylor (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u) :
    mean u (positiveCone n) (fun x => exp (W b u x)) =
      1 + epsilon b u ^ 2 / 2 * moment b u (positiveCone n) 2 +
        epsilon b u ^ 3 / 6 * moment b u (positiveCone n) 3 +
        mean u (positiveCone n) (fun x => remainder (W b u x)) := by
  have hm := density_mass_pos (regular_integrable hn (zero_lt_one.trans_le hu) hun)
  have hz := mean_V_zero b hn hu hun hparam hb positive_perm
  obtain ⟨hi, hc⟩ := integrate_cubic b hn hu hun hm hz (1/2) (1/6)
  have hr := remainder_integrable b hn hu hun hparam hb he
  have h (w : ℝ) : exp w = cubic (1/2) (1/6) w + remainder w := by
    rw [exp_taylor, cubic]
    ring
  have hadd : mean u (positiveCone n) (fun x => exp (W b u x)) =
      mean u (positiveCone n) (fun x => cubic (1/2) (1/6) (W b u x)) +
        mean u (positiveCone n) (fun x => remainder (W b u x)) := by
    unfold mean
    simp_rw [h, add_mul]
    rw [integral_add hi.integrableOn hr.integrableOn, add_div]
  rw [hadd, hc]
  ring

theorem integrated_minorant (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {p q : ℝ} (hminor : ∀ w : ℝ, 1 + w + p*w^2 + q*w^3 ≤ exp w) :
    1 + p * epsilon b u ^ 2 * moment b u (singleCone n) 2 +
        q * epsilon b u ^ 3 * moment b u (singleCone n) 3 ≤
      mean u (singleCone n) (fun x => exp (W b u x)) := by
  have hm := single_mass_pos hn (zero_lt_one.trans_le hu) hun
  have hz := mean_V_zero b hn hu hun hparam hb single_perm
  obtain ⟨hi, hc⟩ := integrate_cubic b hn hu hun hm hz p q
  rw [← hc, mean, mean]
  have ht : Integrable (fun x => exp (W b u x) * density (regularForm n u) x) := by
    simp_rw [W, tilt b he]
    exact basis_integrable b
  apply div_le_div_of_nonneg_right _ hm.le
  exact integral_mono hi.integrableOn ht.integrableOn fun x =>
    mul_le_mul_of_nonneg_right (hminor _) (exp_pos _).le

def A (u p : ℝ) :=
  p * moment b u (singleCone n) 2 - moment b u (positiveCone n) 2 / 2

def B (u q : ℝ) :=
  q * moment b u (singleCone n) 3 - moment b u (positiveCone n) 3 / 6

/-- The lower bound before testing the sign. No division by a possibly zero norm. -/
theorem gaussian_lower_bound (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {p q : ℝ} (hminor : ∀ w : ℝ, 1 + w + p*w^2 + q*w^3 ≤ exp w) :
    epsilon b u ^ 2 * (A b u p + epsilon b u * B b u q) -
        mean u (positiveCone n) (fun x => remainder (W b u x)) ≤
      mean u (singleCone n) (fun x => exp (W b u x)) -
        mean u (positiveCone n) (fun x => exp (W b u x)) := by
  rw [integrated_taylor b hn hu hun hparam hb he]
  unfold A B
  linarith only [integrated_minorant b hn hu hun hparam hb he hminor]

/-- The chart sign test, with the actual regular and basis prices. -/
theorem price_of_test (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {p q : ℝ} (hminor : ∀ w : ℝ, 1 + w + p*w^2 + q*w^3 ≤ exp w)
    (htest : mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 <
      A b u p + epsilon b u * B b u q) :
    regularPrice n u < price (basisForm b) := by
  have hu' := zero_lt_one.trans_le hu
  have h₀ := density_mass_pos (regular_integrable hn hu' hun)
  have h₁ := single_mass_pos hn hu' hun
  have hp : 0 < regularPrice n u - n := by
    rw [regularPrice, price, add_sub_cancel_left]
    exact div_pos h₁ h₀
  have hd : 0 < mean u (positiveCone n) (fun x => exp (W b u x)) := by
    simp only [mean, W, tilt b he]
    exact div_pos (density_mass_pos (basis_integrable b)) h₀
  have h := (div_lt_iff₀ (pow_pos he 2)).mp htest
  rw [mul_comm] at h
  have hdiff := lt_of_lt_of_le (sub_pos.mpr h)
    (gaussian_lower_bound b hn hu hun hparam hb he hminor)
  have hr := (one_lt_div hd).mpr (sub_pos.mp hdiff)
  rw [← gaussian_ratio b he, one_lt_div hp] at hr
  exact (sub_lt_sub_iff_right _).mp hr

/-- Integrated comparison for any continuous lower quadratic estimate on the
interpolated form. Coercivity is required only on the positive cone. -/
theorem fourth_comparison (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {H : (Fin n → ℝ) → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ positiveCone n, ∀ t ∈ Set.Icc (0 : ℝ) 1, c * (∑ i, x i ^ 2) ≤ H x t)
    (hle : ∀ x ∈ positiveCone n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H x t ≤ (1-t)*regularForm n u x + t*basisForm b x) :
    mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 ≤
      epsilon b u ^ 2 * (∫ x in positiveCone n, fourth b u H x) /
        (∫ x in positiveCone n, density (regularForm n u) x) := by
  have hr := (remainder_integrable b hn hu hun hparam hb he).integrableOn (s := positiveCone n)
  have hf := (fourth_integrable b u hH hc hl).const_mul (epsilon b u ^ 4)
  have h := setIntegral_mono_on hr hf open_positiveCone.measurableSet
    (fun x hx => remainder_le_fourth b he x (hH.comp (continuous_const.prodMk continuous_id))
      (hle x hx))
  rw [integral_const_mul] at h
  have hm := density_mass_pos (regular_integrable hn (zero_lt_one.trans_le hu) hun)
  rw [mean, div_right_comm]
  apply div_le_div_of_nonneg_right _ hm.le
  exact (div_le_iff₀ (pow_pos he 2)).mpr (by linarith only [h])

/-- Take the axis estimate on the entire interpolation segment (the first
raised Gaussian weight). Its endpoint need not be coercive off the cone. -/
theorem signed_fourth_comparison (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (hparam : u = parameter b) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u)
    {r : ℝ} (hr : 0 < cos r ^ 2) (hs : SignedCondition b r) :
    mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 ≤
      epsilon b u ^ 2 * (∫ x in positiveCone n, fourth b u
        (fun y t => (1-t)*regularForm n u y + t*(cos r ^ 2 * (∑ i, y i)^2)) x) /
        (∫ x in positiveCone n, density (regularForm n u) x) := by
  obtain ⟨c, hc, hq⟩ := regular_coercive hn hu hun
  apply fourth_comparison b hn hu hun hparam hb he
    (by unfold Function.uncurry regularForm; fun_prop) (lt_min hc hr)
  · intro x hx t ht
    have h₀ : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h₁ := (mul_le_mul_of_nonneg_right (min_le_left c (cos r ^ 2)) h₀).trans (hq x)
    have h₂ := (mul_le_mul_of_nonneg_right (min_le_right c (cos r ^ 2)) h₀).trans
      (mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg (fun i _ => (hx i).le)) hr.le)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h₂ ht.1]
  · exact fun x _ _ ht => add_le_add_right (mul_le_mul_of_nonneg_left (hs x) ht.1) _

omit [FiniteDimensional ℝ E] in
theorem parameter_bounds (hn : 1 < n) (hb : ∀ i, ‖b i‖ = 1)
    {r : ℝ} (hs : SignedCondition b r) :
    capParameter n r ≤ parameter b ∧ parameter b < n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  rw [parameter, le_div_iff₀ hn₀, div_lt_iff₀ hn₀]
  constructor
  · have h := hs (fun _ => 1)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    unfold capParameter
    linarith only [h]
  · let k : Fin n := ⟨0, by omega⟩
    let l : Fin n := ⟨1, by omega⟩
    have hkl : b k ≠ b l := b.injective.ne (by simp [k, l])
    have hs' : ⟪b k, b l⟫ < 1 := by
      have hd := pow_pos (norm_sub_pos_iff.mpr hkl) 2
      rw [norm_sub_sq_real, hb, hb] at hd
      linarith
    have hle (i j : Fin n) : ⟪b i, b j⟫ ≤ 1 := by
      simpa [hb] using real_inner_le_norm (b i) (b j)
    rw [basisForm, Basis.equivFun_symm_apply, siteGram_sum]
    simp only [one_mul]
    calc
      _ < ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
        sum_lt_sum (fun i _ => sum_le_sum fun j _ => hle i j)
          ⟨k, mem_univ _, sum_lt_sum (fun j _ => hle k j) ⟨l, mem_univ _, hs'⟩⟩
      _ = _ := by simp

/-- Specialize to a nonregular chamber at the target parameter. The only
regular-price input is strict monotonicity between `K` and `K'` if distinct. -/
theorem signed_price {r : ℝ} (hn : 1 < n) (hk : 1 < capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r)
    (hnot : ¬ RegularChamber b (capParameter n r))
    (hmono : capParameter n r < parameter b →
      regularPrice n (capParameter n r) < regularPrice n (parameter b))
    (a : ℝ) (htest : 0 < epsilon b (parameter b) →
      mean (parameter b) (positiveCone n) (fun x => remainder (W b (parameter b) x)) /
        epsilon b (parameter b) ^ 2 <
      A b (parameter b) (tangentP a) + epsilon b (parameter b) * B b (parameter b) (tangentQ a)) :
    regularPrice n (capParameter n r) < price (basisForm b) := by
  obtain ⟨hle, hun⟩ := parameter_bounds b hn hb hs
  rcases (show 0 ≤ epsilon b (parameter b) from Real.sqrt_nonneg _).eq_or_lt with hz | he
  · have hreg := (epsilon_zero_iff b).mp hz.symm
    rw [price_of_epsilon_zero b hz.symm]
    exact hmono (lt_of_le_of_ne hle (fun h => hnot (h.symm ▸ hreg)))
  have hprice : regularPrice n (capParameter n r) ≤ regularPrice n (parameter b) := by
    rcases hle.eq_or_lt with h | h
    · rw [h]
    · exact (hmono h).le
  exact hprice.trans_lt (price_of_test b hn (hk.le.trans hle) hun rfl hb he
    (tangent_minorant a) (htest he))

end ChartGaussian
end
end SphericalCovering
