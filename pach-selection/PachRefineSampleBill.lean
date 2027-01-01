module

public import PachRefineSampleHull
public import PachRefineEnlarge

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d k : ℕ} {r W s a b f α : ℝ}

def densityCost (d : ℕ) (r s : ℝ) := 2*(d:ℝ)^12*(s^d)/(r^d)

def shiftCost (V d : ℝ) := 2*(d^12/V)

def totalBill (d V κ α W : ℝ) := 8*d^32*(d^2+1)*exp (2+W)*κ*α/V

lemma cancel_bill (hr : 0 < r) (hs : 0 < s) {V : ℝ} (hV : 0 < V) :
    2*d*√((d:ℝ)^12)*densityCost d r s*shiftCost V d*
      ((d:ℝ)*(α*(((d:ℝ)^2+1)*(ballKappa d*(r^d*exp (2+W)))/s^d))) =
      totalBill d V (ballKappa d) α W := by
  rw [show (d:ℝ)^12 = ((d:ℝ)^6)^2 by ring,sqrt_sq (by positivity)]
  unfold totalBill shiftCost densityCost
  field_simp
  ring

lemma bill_mono {V Q : ℝ} (hd : 0 < d) (hV : 0 < V) (hQ : V ≤ Q) (hα : 0 < α) :
    totalBill d Q (ballKappa d) α W ≤ totalBill d V (ballKappa d) α W := by
  have hp := ballKappa_pos hd
  exact div_le_div_of_nonneg_left (by positivity) hV hQ

lemma bill_envelope {V : ℝ} (hV : 0 < V) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (hα : 0 < α) (hw : 0 ≤ W) (large : 2 ≤ r*d)
    {A : EuclideanSpace ℝ (Fin d)} (ha : ‖A‖ ≤ 2) :
    2*d*√((d:ℝ)^12)*densityCost d r s*shiftCost V d*
      ((d:ℝ)*(α*volume.real (envelope A r s W))) ≤ totalBill d V (ballKappa d) α W := by
  rw [← cancel_bill hr hs hV]
  have bn : 0 ≤ densityCost d r s := by unfold densityCost; positivity
  have hn : 0 ≤ shiftCost V d := by unfold shiftCost; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (envelope_volume hd ha hr hs hw large) hα.le) (Nat.cast_nonneg _))
    (by positivity)

lemma original_density {Ω : Type} [Fintype Ω] {X : Ω → Vec d} {p : Ω → ℝ}
    (P : Pack X p r) (hd : 0 < d) (hr : 0 < r) (hp : ∀ j, 0 ≤ p j)
    (size : P.V ≤ 2*(ballKappa d*s^d)) (i : P.I) (j : Ω) :
    P.ν i j ≤ densityCost d r s*p j := by
  have kp := ballKappa_pos hd
  apply le_of_mul_le_mul_right _ (mul_pos kp (pow_pos hr d))
  refine (P.density i j).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left size (by positivity)) (hp j)).trans_eq ?_)
  unfold densityCost
  field_simp

lemma bill_at_retention {b A η G : ℝ} (hb : 0 < b) (W : ℝ) :
    let d := ((k:ℝ)+1)
    let V := b^k/(2*(k.factorial:ℝ))
    let κ := ballKappa (k+1)
    let β := exp (-(A*d^η))/((k.factorial:ℝ)*κ)
    32*d^32*(d^2+1)*exp (2+W-A*d^η) ≤ exp G*b^k →
    totalBill d V κ (2*β) W ≤ exp G := by
  intro d V κ β h
  apply le_of_mul_le_mul_right _ (pow_pos hb k)
  refine le_trans (le_of_eq ?_) h
  have kp : 0 < κ := ballKappa_pos (Nat.succ_pos k)
  unfold totalBill β V
  rw [sub_eq_add_neg,exp_add (2+W) (-(A*d^η))]
  field_simp
  ring

end PachSelection.Refine
