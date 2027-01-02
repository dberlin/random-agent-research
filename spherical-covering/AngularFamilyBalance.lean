module

public import AngularFamilyJetCharge
public import AngularMiddleProof.Family46Balance
import all AngularFamilyPower
import all AngularFamilyDot
import all AngularFamilyCoeffs
import all AngularBandsPolynomial

/-! The auxiliary residual on the diagonal. The external factor x−r
vanishes identically before the total derivative. Keep the two moment
columns signed until after subtraction, including the constant term. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal Exterior.C14 IntegerMatrix Real Set Finset
open Expansion (speed)
open Exterior.C16 (Jet)
open Radial (shift M)
noncomputable section
local notation "A" => Icc (6:ℝ) 7
local notation "I" => Icc (0:ℝ) 1
variable {K T : ℝ}

/-- Order-1122 signed radial balance kernel, before moving the axis. -/
def taylorV (K r : ℝ) :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1), Family.w 46 K k j * r^(k-j) *
    (family.c K k*series 46 (k+1) (j+1) 1122 r - family.B K k*series 46 k j 1122 r)

/-- Both normalized C and B use the same power of the radial speed.
Only C has the outer square-root multiplier. -/
theorem balance_polynomial (hk : K ∈ A) :
    let p := family.data 46 K
    Polynomial.N3 46 K p.degree p.C p.B = fun T => taylorV K (speed 46 K*T) := by
  intro p
  funext t
  have hp : 0 < √K := sqrt_pos.mpr (by linarith only [hk.1])
  rw [Polynomial.N3,show p.degree = 30 by rfl,← Family.speed_mul,taylorV,
    Polynomial.expandPoly,Polynomial.expandPoly,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.mixedPoly,Polynomial.mixedPoly,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Family.w,← (Family.speed_factors (covers hk)).1,mul_pow,mul_pow]
  simp only [p,Family.data,Nat.add_zero]
  rw [show speed 46 K ^ k = speed 46 K ^ (k-j) * speed 46 K ^ j by
    rw [← pow_add,Nat.sub_add_cancel hj']]
  field_simp

/-- The analytic error simultaneously controls the value and both total
physical derivatives, including at the two endpoints of the T interval. -/
theorem balance_error (hk : K ∈ A) :
    Jet (fun t => (family.data 46 K).v 46 K t - taylorV K (speed 46 K*t)) (1/10^80) 58 := by
  have h := Polynomial.third_error (covers hk) (small hk)
  rw [balance_polynomial hk] at h
  exact h

/-- Signed coefficient at radial power i. The moment in the B column is
one row lower than that in the normalized C column. -/
def vCoeff (K : ℝ) (i : ℕ) :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1), Family.w 46 K k j *
    (family.c K k*shift (k-j) (M (k+1) (j+1)) i - family.B K k*shift (k-j) (M k j) i)

theorem taylorV_eq (K r : ℝ) : taylorV K r = ∑ i ∈ range 1152, vCoeff K i*r^i := by
  change taylorV K r = Radial.eval r (vCoeff K)
  unfold taylorV vCoeff
  rw [Radial.eval_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [Radial.eval_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Radial.eval_mul,Radial.eval_sub,Radial.eval_mul,Radial.eval_mul,
    Radial.eval_M r (by omega),Radial.eval_M r (by omega)]
  ring

/-- The sole coefficient comparison, charging the omitted high powers
as well as the rounding of the retained signed rows. -/
def BalanceCharge : Prop := ∀ K ∈ A,
  (∑ i ∈ range 1152, |vCoeff K i-vTable.radialCoeff K i| * 2.33^i * (1+(i:ℝ)^2)) ≤ 2e-18

theorem balance_fits (h : BalanceCharge) : vTable.FitsJet taylorV :=
  vTable.fit_of_charge (n := 1152) (by decide +kernel) (by decide +kernel) taylorV_eq h

private lemma table_one (hs : vTable.passes 6 600 = true) (hk : K ∈ A) :
    Slope.One (fun t => vTable.eval K (speed 46 K*t)) 6e-18 1.4e-15 := by
  let v := speed 46 K
  have hv : v ∈ Icc (0:ℝ) 2.33 := Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)
  have hf (t : ℝ) : HasDerivAt (fun y => vTable.eval K (v*y)) (deriv (vTable.eval K) (v*t)*v) t := by
    have hd : DifferentiableAt ℝ (vTable.eval K) (v*t) :=
      (FamilyJet.hasDerivAt_first vTable.dr vTable.dz vTable.denominator vTable.rows
        (v*t) (2*K-13)).differentiableAt
    have hb : HasDerivAt (fun y => v*y) v t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul v
    exact hd.hasDerivAt.comp t hb
  have hr (t : ℝ) (ht : t ∈ I) : v*t ∈ Icc (0:ℝ) 2.33 :=
    ⟨mul_nonneg hv.1 ht.1,(mul_le_of_le_one_right hv.1 ht.2).trans hv.2⟩
  refine ⟨fun t ht => (vTable.sound hs hk (hr t ht)).1.trans (by norm_num),
    fun t _ => (hf t).differentiableAt,?_⟩
  intro t ht
  change |deriv (fun y => vTable.eval K (v*y)) t| ≤ _
  rw [(hf t).deriv,abs_mul,abs_of_nonneg hv.1]
  exact (mul_le_mul (vTable.sound hs hk (hr t ht)).2 hv.2 hv.1 (by norm_num)).trans
    (by norm_num)

/-- Balance budget of the original diagonal fields. This uses the total
T derivative, not a partial derivative of either moment column. -/
theorem balance_of_fit (hf : vTable.FitsJet taylorV) (hs : vTable.passes 6 600 = true) (hk : K ∈ A) :
    Slope.One ((family.data 46 K).v 46 K) 3.2e-17 8e-14 := by
  refine Polynomial.recover_one ?_ (balance_error hk).first (by norm_num) (by norm_num)
  have he := (vTable.fit_jet hf hk).two
  have ht := table_one hs hk
  have ha : (fun t => taylorV K (speed 46 K*t) - vTable.eval K (speed 46 K*t)) +
      (fun t => vTable.eval K (speed 46 K*t)) = fun t => taylorV K (speed 46 K*t) := by
    funext t
    exact sub_add_cancel _ _
  refine ⟨?_,?_,?_⟩
  · intro t h
    have hb := (abs_add_le _ _).trans (add_le_add (he.val t h) (ht.val t h))
    rw [sub_add_cancel] at hb
    exact hb.trans (by norm_num)
  · intro t h
    have hb := (he.diff t h).add (ht.diff t h)
    rwa [ha] at hb
  intro t h
  have hd := ((he.diff t h).hasDerivAt.add (ht.diff t h).hasDerivAt).deriv
  rw [ha] at hd
  rw [hd]
  exact (abs_add_le _ _).trans ((add_le_add (he.slope t h) (ht.slope t h)).trans (by norm_num))

theorem balance_of_charge (h : BalanceCharge) (hs : vTable.passes 6 600 = true) (hk : K ∈ A) :
    Slope.One ((family.data 46 K).v 46 K) 3.2e-17 8e-14 := balance_of_fit (balance_fits h) hs hk

end
open Power

/-- At radial power i the parameter polynomial has two columns with the
same shift. The power row for each field already includes its weight. -/
noncomputable def vPower (i a : ℕ) : ℝ :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    (entry (factor c k j false) a * shift (k-j) (M (k+1) (j+1)) i -
      entry (factor b k j false) a * shift (k-j) (M k j) i)

theorem vCoeff_eq_power (K : ℝ) (i : ℕ) :
    vCoeff K i = ∑ j ∈ range 54, vPower i j * (2*K-13)^j := by
  change vCoeff K i = reconstruct K (vPower i)
  unfold vCoeff vPower
  rw [reconstruct_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [reconstruct_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 30 := by have := mem_range.mp hk; have := mem_range.mp hj; omega
  rw [reconstruct_sub,reconstruct_factor _ _ _ _ hj',reconstruct_factor _ _ _ _ hj']
  simp only [Bool.false_eq_true,↓reduceIte,Family46.family,mul_one]
  ring

namespace BalanceDot
open Dot Dot.Acc
variable {bits i k j : ℕ} {s : Samples}

def pair (s : Samples) (i k j : ℕ) (u : Acc) : Acc :=
  let a := sample 1122 (k-j) i (s.M (k+1) (j+1))
  let v := sample 1122 (k-j) i (s.M k j)
  (u.push (factor b k j false) (opposite v)).push (factor c k j false) a

private noncomputable def term (i k j a : ℕ) :=
  entry (factor c k j false) a * shift (k-j) (M (k+1) (j+1)) i -
    entry (factor b k j false) a * shift (k-j) (M k j) i

private lemma pair_controls (hs : s.Valid bits i) (hk : k ∈ range 31) (hj : j ∈ range (k+1))
    {u : Acc} {f : ℕ → ℝ} (hu : u.Controls bits f) :
    (pair s i k j u).Controls bits (fun a => term i k j a + f a) := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hd : k-j ≤ 30 := by omega
  have hv := sample_M hs (show k ≤ 31 by omega) (show j ≤ k by omega) hd
  have ha := sample_M hs (show k+1 ≤ 31 by omega) (show j+1 ≤ k+1 by omega) hd
  have h₁ := hu.push_controls (factor b k j false) (negative hv)
  simpa only [term,pair,mul_neg,sub_eq_add_neg,add_assoc] using
    h₁.push_controls (factor c k j false) ha

def dot (s : Samples) (i : ℕ) : Acc :=
  foldRows (fun k => foldRows (pair s i k) (k+1)) 31 empty

theorem dot_controls (hs : s.Valid bits i) : (dot s i).Controls bits (vPower i) := by
  have hu := fold_controls (fun k => foldRows (pair s i k) (k+1))
    (fun k a => ∑ j ∈ range (k+1), term i k j a) 31
    (fun k hk _ _ hv => fold_controls _ (term i k) _ (fun j hj => pair_controls hs hk hj) hv)
    (empty_controls bits)
  unfold vPower
  simpa only [dot,term,add_zero] using hu

def check (s : Samples) (bits i : ℕ) : Bool := JetCharge.test vTable 244 bits i (dot s i)

theorem certified (hb : 244 ≤ bits) (hs : s.Valid bits i) (hc : check s bits i = true) :
    JetCharge.Certified vTable 244 i (vPower i) :=
  JetCharge.certified hb (dot_controls hs) hc

theorem charge (h : ∀ i < 1152, JetCharge.Certified vTable 244 i (vPower i)) : BalanceCharge :=
  JetCharge.charge (by decide : 1152 ≤ 1153) (by decide +kernel) rfl vCoeff_eq_power h

/-- The signed coefficient comparison is reduced to one integer row
test at each order, with precision selected separately for each row. -/
theorem fits (h : ∀ i < 1152, ∃ bits, 244 ≤ bits ∧ bits ≤ 2304 ∧
    check (Moments.samples bits) bits i = true) : vTable.FitsJet taylorV := by
  apply balance_fits
  apply charge
  intro i hi
  obtain ⟨bits,hb,hb',hc⟩ := h i hi
  exact certified hb (Moments.valid hb' i) hc

end BalanceDot

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
