module

public import ExteriorCostRecurrence
public import ExteriorCostRing

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 C14 Diagonal Finset

/-! Evaluate the two base moments before transporting them to higher orders.
The two inputs of each Horner step are consecutive scaled coefficients. Advancing
one parity while exchanging the inputs keeps opposite signs together. -/

namespace Seeds

def wallisJet : Jet := ((1 : Jet).ratio 250662827463100050241 (2*10^20)).inflate 1

def rowJet (t : Jet) : List ℤ → Jet
  | [] => 0
  | a::p => (1 : Jet).ratio a den.toNat + t * rowJet t p

def initialJet (t : Jet) (p : List ℤ) : Jet :=
  (wallisJet * (1 + t * rowJet t p)).inflate 1

def nextJet (t a : Jet) (m k : ℕ) : Jet :=
  ((1 + t.scale ((m:ℤ)+k-1)) * a).ratio 4 (k+2)

def horner (t z : Jet) (m : ℕ) : ℕ → ℕ → Jet → Jet → Jet
  | 0, _, _, _ => 0
  | n+1, k, a, b => a + z * horner t z m n (k+1) b (nextJet t a m k)

end Seeds

open Seeds

def Jet.seedMoment (t init χ : Jet) (m : ℕ) : Jet :=
  horner t (χ.ratio 1 2) m 180 0 init (Jet.const (-2))

def Jet.seed₀ (t χ : Jet) : Jet := Jet.seedMoment t (initialJet t coeff₀) χ 0
def Jet.seed₁ (t χ : Jet) : Jet := Jet.seedMoment t (initialJet t coeff₁) χ 1

variable {s : Strip} {τ x w u v ν X Y : ℝ} {t χ a b z : Jet}

private lemma holds_row (ht : Jet.Holds X Y t τ) (p : List ℤ) :
    Jet.Holds X Y (rowJet t p) (AxisPolynomial.P.row τ p / (den:ℝ)) := by
  induction p with
  | nil =>
    change Jet.Holds X Y 0 ((0:ℝ) / (den:ℝ))
    rw [zero_div]
    exact Jet.Holds.zero
  | cons c p ih =>
    change Jet.Holds X Y _ (((c:ℝ) + τ * AxisPolynomial.P.row τ p) / (den:ℝ))
    rw [rowJet, add_div, mul_div_assoc]
    refine Jet.Holds.add ?_ (ht.mul ih)
    have h := Jet.Holds.ratio (X := X) (Y := Y) Jet.Holds.one c
      (by decide : 0 < den.toNat)
    rw [mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg (by decide : 0 ≤ den)] at h
    exact h

private lemma holds_initial (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    {p : List ℤ} {r : ℝ} (hr : |r - seedValue w τ p| ≤ 1/10^24) :
    Jet.Holds X Y (initialJet t p) r := by
  have hw : Jet.Holds X Y wallisJet w := by
    apply (Jet.Holds.one.ratio 250662827463100050241 (by decide : 0 < (2*10^20:ℕ))).inflate
    norm_num [Jet.unit, abs_le]
    constructor <;> linarith only [hc.wallis.1, hc.wallis.2]
  apply Jet.Holds.inflate (a := seedValue w τ p)
  · rw [seedValue, mul_div_assoc]
    exact hw.mul (Jet.Holds.one.add (ht.mul (holds_row ht p)))
  · exact hr.trans (by norm_num [Jet.unit])

private lemma holds_next (ht : Jet.Holds X Y t τ) (m k : ℕ)
    (ha : Jet.Holds X Y a (2^k * coeffAt τ u v m 0 k)) :
    Jet.Holds X Y (nextJet t a m k) (2^(k+2) * coeffAt τ u v m 0 (k+2)) := by
  have h := ((Jet.Holds.one.add (ht.scale ((m:ℤ)+k-1))).mul ha).ratio 4
    (by omega : 0 < k+2)
  rw [coeffAt, nextJet]
  push_cast at h ⊢
  convert h using 1
  rw [pow_add]
  field_simp
  ring

private lemma holds_horner (ht : Jet.Holds X Y t τ) (hz : Jet.Holds X Y z (x/2))
    (m n k : ℕ) (ha : Jet.Holds X Y a (2^k * coeffAt τ u v m 0 k))
    (hb : Jet.Holds X Y b (2^(k+1) * coeffAt τ u v m 0 (k+1))) :
    Jet.Holds X Y (horner t z m n k a b)
      (∑ i ∈ range n, 2^k * coeffAt τ u v m 0 (k+i) * x^i) := by
  induction n generalizing k a b with
  | zero => rw [horner, sum_range_zero]; exact Jet.Holds.zero
  | succ n ih =>
    rw [horner, sum_range_succ', Nat.add_zero k, pow_zero, mul_one, add_comm (∑ _ ∈ _, _)]
    apply ha.add
    have h := hz.mul (ih (k+1) hb (holds_next ht m k ha))
    convert h using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show k+(i+1) = k+1+i by omega, pow_succ, pow_succ]
    ring

theorem Cell.holds_seedMoment (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    (hx : Jet.Holds X Y χ x) (m : ℕ) (ha : Jet.Holds X Y a (initialZero τ u v m)) :
    Jet.Holds X Y (Jet.seedMoment t a χ m) (approxM τ u v x m 0) := by
  have hz := hx.ratio 1 (by decide : 0 < (2:ℕ))
  norm_num at hz
  have h₀ : Jet.Holds X Y a (2^0 * coeffAt τ u v m 0 0) := by
    rw [pow_zero, one_mul, coeffAt, initialAt]
    exact ha
  have h₁ : Jet.Holds X Y (Jet.const (-2)) (2^(0+1) * coeffAt τ u v m 0 (0+1)) := by
    rw [coeffAt_linear hc.inv_dim m]
    simpa using (Jet.Holds.const (X := X) (Y := Y) (-2))
  simpa only [Jet.seedMoment, approxM, Nat.sub_zero, Nat.zero_add, pow_zero, one_mul] using
    holds_horner ht hz m 180 0 h₀ h₁

theorem Cell.holds_seed₀ (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    (hx : Jet.Holds X Y χ x) : Jet.Holds X Y (Jet.seed₀ t χ) (approxM τ u v x 0 0) := by
  exact hc.holds_seedMoment ht hx 0 (holds_initial hc ht hc.seed₀)

theorem Cell.holds_seed₁ (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    (hx : Jet.Holds X Y χ x) : Jet.Holds X Y (Jet.seed₁ t χ) (approxM τ u v x 1 0) := by
  exact hc.holds_seedMoment ht hx 1 (holds_initial hc ht hc.seed₁)

end SphericalCovering.AngularLoss.Exterior.FieldCost
