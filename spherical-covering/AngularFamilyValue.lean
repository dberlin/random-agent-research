module

public import AngularFamilyResidual
public import AngularFamilyB
public import AngularBandsPolynomial
import all AngularFamilyResidual
import all AngularBandsPolynomial

/-! The first diagonal residual of the 46-dimensional family. On the
axis the C term vanishes identically. The radial Taylor polynomial thus
uses only the guide, the mass and the H table; both total derivatives in
the physical argument include the speed of the moving axis. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal Exterior.C14 IntegerMatrix Real Set Finset
open Exterior.C16 (Jet)
open Expansion (speed)
open Filter Topology
local notation "A" => Icc (6:ℝ) 7
local notation "I" => Icc (0:ℝ) 1
variable {K T : ℝ}

private lemma velocity (hk : K ∈ A) : speed 46 K ∈ Icc (0:ℝ) 2.33 :=
  Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)

/-- The actual coefficients meet the moment propagation hypotheses for
all three channels, with speed powers charged before summation. -/
theorem small (hk : K ∈ A) : Polynomial.Small (family.data 46 K) := by
  obtain ⟨hv,hu⟩ := velocity hk
  have hs (i : ℕ) (hi : i ∈ range 31) : |speed 46 K ^ i| ≤ 2.33^30 := by
    rw [abs_pow,abs_of_nonneg hv]
    exact (pow_le_pow_left₀ hv hu _).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hp : 1 ≤ √K := Real.one_le_sqrt.mpr (by linarith only [hk.1])
  refine ⟨show 30 ≤ 56 by decide,?_,?_,?_,(B_mass hk).trans (by norm_num)⟩
  · change |family.L K| ≤ _
    rw [abs_of_pos (L_pos hk)]
    exact (L_bounds hk).2.le.trans (by norm_num)
  · change (∑ i ∈ range 31, |decode h K i * speed 46 K ^ (i+1)|) ≤ _
    refine le_trans (b := ∑ _i ∈ range 31, (10:ℝ)^22*(2.33^30*2.33))
      (sum_le_sum fun i hi => ?_) (by norm_num)
    rw [pow_succ,abs_mul,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul (decoded inputs.1 hk i) (mul_le_mul (hs i hi) hu hv (by norm_num))
      (by positivity) (by norm_num)
  change (∑ i ∈ range 31, |decode c K i * speed 46 K ^ i/√K|) ≤ _
  refine le_trans (b := ∑ _i ∈ range 31, (10:ℝ)^22*2.33^30)
    (sum_le_sum fun i hi => ?_) (by norm_num)
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply (div_le_self (abs_nonneg _) hp).trans
  rw [abs_mul]
  exact mul_le_mul (decoded inputs.2 hk i) (hs i hi) (abs_nonneg _) (by norm_num)

/-- Signed radial form, with 1122 an exclusive Taylor cutoff. -/
def taylorU (K r : ℝ) :=
  family.L K*C16.Gseries 46 1122 r - series 46 0 0 1122 r +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1),
      Family.w 46 K k j * family.h K k * r^(k-j) *
        ((K-1)*series 46 (k+1) (j+1) 1122 r - r*series 46 (k+1) j 1122 r)

private lemma expand (hk : K ∈ A) (T r : ℝ) (a b : ℕ) :
    Polynomial.expandPoly 46 K T r 30 (family.data 46 K).H a b =
      speed 46 K * ∑ k ∈ range 31, ∑ j ∈ range (k+1),
        Family.w 46 K k j * family.h K k * (speed 46 K*T)^(k-j) *
          series 46 (k+a+b) (j+b) 1122 r := by
  rw [Polynomial.expandPoly,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.mixedPoly,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Family.w,← (Family.speed_factors (covers hk)).1,mul_pow,mul_pow]
  simp only [Family.data,pow_succ]
  rw [show speed 46 K ^ k = speed 46 K ^ (k-j) * speed 46 K ^ j by
    rw [← pow_add,Nat.sub_add_cancel h]]
  ring

/-- Identity on the entire real line; the power-variable substitution
precedes differentiation, including at both physical endpoints. -/
theorem price_polynomial (hk : K ∈ A) :
    let p := family.data 46 K
    Polynomial.N1 46 K p.L p.degree p.H = fun T => taylorU K (speed 46 K*T) := by
  intro p
  funext T
  rw [Polynomial.N1,show p.degree = 30 by rfl,show p.L = family.L K by rfl,
    ← Family.speed_mul,expand hk,expand hk]
  have he := (Family.speed_factors (covers hk)).2
  rw [← mul_assoc _ (speed 46 K) _,← mul_assoc _ (speed 46 K) _,he,mul_comm T,
    show ∀ x a b c : ℝ, x-(a-b)-c = x-c+(b-a) by intros; ring]
  unfold taylorU
  rw [add_right_inj]
  simp only [Nat.add_zero,mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

/-- The Taylor truncation errors are simultaneous; these are total
physical derivatives of the signed value residual, not partials in x. -/
theorem value_error (hk : K ∈ A) :
    Jet (fun T => (family.data 46 K).u 46 K T - taylorU K (speed 46 K*T)) (1/10^80) 58 := by
  have h := Polynomial.first_error (covers hk) (small hk)
  rw [price_polynomial hk] at h
  exact h

theorem value_bounds (hk : K ∈ A) (ht : T ∈ I) :
    let e := fun t => (family.data 46 K).u 46 K t - taylorU K (speed 46 K*t)
    |e T| ≤ 1/10^80 ∧ |deriv e T| ≤ 58/10^80 ∧ |deriv (deriv e) T| ≤ 58^2/10^80 := by
  have h := (value_error hk).two
  exact ⟨h.val T ht,(h.slope T ht).trans (by norm_num),(h.slope₂ T ht).trans (by norm_num)⟩

namespace ResidualTable
variable (p : ResidualTable) {F : ℝ → ℝ → ℝ}

/-- Signed coefficient replacement in radial powers. This one charge
covers both total derivatives after substitution of the moving axis. -/
def FitsJet (F : ℝ → ℝ → ℝ) : Prop := ∀ K ∈ A, ∃ m : ℕ, ∃ e : ℕ → ℝ,
  (∑ i ∈ range m, |e i| * 2.33^i * (1+(i:ℝ)^2)) ≤ 2e-18 ∧
  ∀ r, F K r - p.eval K r = ∑ i ∈ range m, e i * r^i

private lemma monomial (hk : K ∈ A) (e : ℝ) (i : ℕ) :
    Jet (fun t => e*(speed 46 K*t)^i) (|e| * 2.33^i * (1+(i:ℝ)^2)) 1 := by
  have hv := velocity hk
  have h₀ : |e*speed 46 K^i| ≤ |e| * 2.33^i := by
    rw [abs_mul,abs_pow,abs_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 i) (abs_nonneg _)
  have h := (((Jet.power i).scale (e*speed 46 K^i)).mono
    (show |e*speed 46 K^i| * 1 ≤ |e| * 2.33^i by rwa [mul_one]) le_rfl).two
  simp only [mul_pow,← mul_assoc]
  refine ⟨by positivity,zero_le_one,⟨⟨fun t ht => (h.val t ht).trans ?_,h.diff,
    fun t ht => (h.slope t ht).trans ?_⟩,h.near,h.diff₂,fun t ht => (h.slope₂ t ht).trans ?_⟩⟩
  · exact le_mul_of_one_le_right (by positivity) (by simp)
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((i:ℝ)-1)]) (by positivity)
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem fit_jet (hf : p.FitsJet F) (hk : K ∈ A) :
    Jet (fun T => F K (speed 46 K*T) - p.eval K (speed 46 K*T)) 2e-18 1 := by
  obtain ⟨m,e,he,h⟩ := hf K hk
  simp only [h]
  exact (Jet.sum (l := range m) (u := fun i t => e i*(speed 46 K*t)^i)
    (w := fun i => |e i| * 2.33^i * (1+(i:ℝ)^2)) zero_le_one
    (fun i _ => monomial hk (e i) i)).mono he le_rfl

/-- All three radial bounds refer to the very same table. -/
def passesJet (a b c : ℤ) : Bool :=
  p.passes a b && FamilyJet.scan₂ p.dr p.dz p.denominator c (10^18) p.rows

private lemma table_two (hs : p.passesJet 12 3400 1550000 = true) (hk : K ∈ A) :
    Slope.Two (fun t => p.eval K (speed 46 K*t)) (12/10^18) (3400/10^18*2.33)
      (1550000/10^18*2.33^2) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hs
  have hv := velocity hk
  have hr (t) (ht : t ∈ I) : speed 46 K*t ∈ Icc (0:ℝ) 2.33 :=
    by rw [Family.speed_mul]; exact Family.axis_initial (covers hk) ht
  have hd (t : ℝ) : HasDerivAt (fun y => p.eval K (speed 46 K*y))
      (deriv (p.eval K) (speed 46 K*t)*speed 46 K) t := by
    have h : DifferentiableAt ℝ (p.eval K) (speed 46 K*t) :=
      (FamilyJet.hasDerivAt_first p.dr p.dz p.denominator p.rows _ (2*K-13)).differentiableAt
    simpa only [Function.comp_def,mul_one] using
      h.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (speed 46 K))
  have hdd (t : ℝ) : HasDerivAt (deriv (fun y => p.eval K (speed 46 K*y)))
      (deriv (deriv (p.eval K)) (speed 46 K*t)*speed 46 K^2) t := by
    have h : DifferentiableAt ℝ (deriv (p.eval K)) (speed 46 K*t) :=
      (FamilyJet.hasDerivAt_second p.dr p.dz p.denominator p.rows _ (2*K-13)).differentiableAt
    rw [show deriv (fun y => p.eval K (speed 46 K*y)) =
      fun x => deriv (p.eval K) (speed 46 K*x)*speed 46 K from funext fun x => (hd x).deriv]
    simpa only [Function.comp_def,mul_one,sq,mul_assoc] using
      (h.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (speed 46 K))).mul_const (speed 46 K)
  refine ⟨⟨?_,fun t _ => (hd t).differentiableAt,?_⟩,
    fun _ _ => Eventually.of_forall fun t => (hd t).differentiableAt,
    fun t _ => (hdd t).differentiableAt,?_⟩
  · intro t ht
    simpa only [Int.cast_ofNat] using (p.sound h₁ hk (hr t ht)).1
  · intro t ht
    rw [(hd t).deriv,abs_mul,abs_of_nonneg hv.1]
    exact mul_le_mul (by simpa only [Int.cast_ofNat] using (p.sound h₁ hk (hr t ht)).2)
      hv.2 hv.1 (by norm_num)
  intro t ht
  rw [(hdd t).deriv,abs_mul,abs_of_nonneg (sq_nonneg (speed 46 K))]
  refine mul_le_mul ?_ (pow_le_pow_left₀ hv.1 hv.2 2) (sq_nonneg _) (by norm_num)
  unfold eval
  simpa only [Int.cast_pow,Int.cast_ofNat] using FamilyJet.sound₂ h₂ (hr t ht) (parameter hk)

private lemma restore {f g : ℝ → ℝ} {a b c : ℝ}
    (h : Slope.Two g a b c) (e : Jet (fun t => f t-g t) 2e-18 1)
    (ha : 2e-18+a ≤ 0.999*1.5e-17) (hb : 2e-18+b ≤ 0.999*8e-15)
    (hc : 2e-18+c ≤ 0.999*8.5e-12) :
    Slope.Two f (0.999*1.5e-17) (0.999*8e-15) (0.999*8.5e-12) := by
  have he : f = (fun t => f t-g t)+g := by ext t; simp
  have hd (t) (ht : t ∈ I) := by
    have hh := (e.two.diff t ht).hasDerivAt.add (h.diff t ht).hasDerivAt
    rw [← he] at hh
    exact hh
  have hdd (t) (ht : t ∈ I) := by
    have hu : deriv f =ᶠ[𝓝 t] deriv (fun t => f t-g t)+deriv g := by
      filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
      have hh := (hv.hasDerivAt.add hw.hasDerivAt).deriv
      rw [← he] at hh
      exact hh
    exact ((e.two.diff₂ t ht).hasDerivAt.add (h.diff₂ t ht).hasDerivAt).congr_of_eventuallyEq hu
  refine ⟨⟨?_,fun t ht => (hd t ht).differentiableAt,?_⟩,?_,
    fun t ht => (hdd t ht).differentiableAt,?_⟩
  · intro t ht
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans (e.two.val t ht),ha,h.val t ht]
  · intro t ht
    rw [(hd t ht).deriv]
    exact (abs_add_le _ _).trans ((add_le_add (e.two.slope t ht) (h.slope t ht)).trans
      (by simpa only [mul_one] using hb))
  · intro t ht
    filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
    exact he.symm ▸ hv.add hw
  intro t ht
  rw [(hdd t ht).deriv]
  exact (abs_add_le _ _).trans ((add_le_add (e.two.slope₂ t ht) (h.slope₂ t ht)).trans
    (by simpa only [one_pow,mul_one] using hc))

/-- The price budget of `Data.Budgets`, with both powers of the speed
charged separately. The only inputs are signed coefficient replacement
and three integer Bernstein scans. -/
theorem price (hf : p.FitsJet taylorU) (hs : p.passesJet 12 3400 1550000 = true) (hk : K ∈ A) :
    Slope.Two ((family.data 46 K).u 46 K) 1.5e-17 8e-15 8.5e-12 :=
  Polynomial.recover_two (restore (p.table_two hs hk) (p.fit_jet hf hk)
    (by norm_num) (by norm_num) (by norm_num)) (value_error hk)
    (by norm_num) (by norm_num) (by norm_num)

end ResidualTable
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
