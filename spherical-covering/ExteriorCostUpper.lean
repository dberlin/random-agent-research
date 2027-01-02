module

public import ExteriorCostApply

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 Real

/-- The second side of the cost estimate, with the same reserve on the
numerator as in the lower estimate. -/
def Upper (s : Strip) (τ x : ℝ) : Prop :=
  ∀ w u v ν, Cell s τ x w u v ν →
    target s τ x u v ν ≤ (s.b.delta-0.001 + 0.4)*approxM τ u v x 0 0 - 2/10^9

namespace Jet

/-- Form the signed difference before taking the lower bound, retaining
correlation between the two occurrences of the zeroth moment. -/
def upperGap (s : Strip) (m p : Jet) :=
  m.ratio (reserve s + 400) 1000 - (1 : Jet).ratio 2 (10^9) - p

/-- Both sides share the contracted coefficients, signed model and tail. -/
def checkBoth (s : Strip) (r t T z : Jet) (M : ℕ → ℕ → Jet) : Bool :=
  let b := contractedJet s r t T z M
  let p := lowJet s r t (M 0 0) b
  let h : ℤ := highBudget s b
  decide (h ≤ p.lower) && decide (h ≤ (upperGap s (M 0 0) p).lower)

variable {s : Strip} {X Y τ χ : ℝ} {r t T z : Jet} {M : ℕ → ℕ → Jet}

private theorem gap_holds (s : Strip) {m p : Jet} {a b : ℝ}
    (hm : Holds X Y m a) (hp : Holds X Y p b) :
    Holds X Y (upperGap s m p) ((s.b.delta-0.001 + 0.4)*a - 2/10^9 - b) := by
  have e := hm.ratio (reserve s + 400) (show 0 < 1000 by decide)
  have he : ((reserve s + 400 : ℤ):ℝ)*a/(1000:ℕ) = (s.b.delta-0.001 + 0.4)*a := by
    cases s <;> norm_num [reserve,Strip.b] <;> ring
  rw [he] at e
  have h₂ := (Holds.one (X := X) (Y := Y)).ratio 2 (show 0 < 10^9 by decide)
  simp only [Int.cast_ofNat,mul_one,Nat.cast_pow,Nat.cast_ofNat] at h₂
  exact (e.sub h₂).sub hp

private theorem tail_le_gap {b : ℕ → ℕ → Jet} {p : Jet} {a : ℝ}
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (hp : Holds X Y p a)
    (h : decide ((highBudget s b : ℤ) ≤ p.lower) = true) :
    tailSum s (fun i j => ((b i j).bound:ℝ)/unit) ≤ a := by
  rw [tailSum_natCast_div,← highBudget_eq]
  refine le_trans ?_ (hp.lower_le hX hY)
  apply div_le_div_of_nonneg_right _ unit_pos.le
  exact_mod_cast (of_decide_eq_true h : (highBudget s b : ℤ) ≤ p.lower)

variable (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (ht : Holds X Y t τ) (hz : Holds X Y z χ)
  (hc : ∀ w u v ν, Cell s τ χ w u v ν → Holds X Y r (√(scaleSq τ χ ν)) ∧
    Holds X Y T (center τ χ ν) ∧ ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (approxM τ u v χ m j))
  (h : checkBoth s r t T z M = true)

include hX hY ht hz hc h

set_option exponentiation.threshold 512 in
theorem upper_of_check : Upper s τ χ := by
  intro w u v ν hw
  obtain ⟨hr,hT,hM⟩ := hc w u v ν hw
  let b := contractedJet s r t T z M
  have hb := hw.tail_bound (bound := fun i j => ((b i j).bound:ℝ)/unit)
    (fun i hi j hj _ => (contracted_holds hr ht hT hz hM hi hj).abs_le hX hY)
  have hg := gap_holds s (hM 0 (by decide) 0 le_rfl) (low_holds s hr ht hT hz hM)
  unfold checkBoth at h
  exact (sub_le_sub_iff_right (lowTarget s τ χ u v ν)).mp
    ((le_abs_self _).trans (hb.trans (tail_le_gap hX hY hg (Bool.and_eq_true_iff.mp h).2)))

set_option exponentiation.threshold 512 in
theorem test_of_checkBoth : Test s τ χ := by
  unfold checkBoth at h
  exact test_of_check hX hY ht hz hc (Bool.and_eq_true_iff.mp h).1

theorem both_of_check : Test s τ χ ∧ Upper s τ χ :=
  ⟨test_of_checkBoth hX hY ht hz hc h, upper_of_check hX hY ht hz hc h⟩

end Jet
end SphericalCovering.AngularLoss.Exterior.FieldCost
