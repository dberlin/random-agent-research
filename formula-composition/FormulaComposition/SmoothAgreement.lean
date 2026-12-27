module

public import FormulaComposition.SmoothComposition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real
open scoped Classical

variable {k D u : ℕ} {γ c δ : ℝ} {H : Bits k → Bool} {ψ : Bits k → ℝ}

/-- Agreement here uses the normalized absolute dual weight, not the
uniform input law. -/
def LowAgreement (H : Bits k → Bool) (ψ : Bits k → ℝ) (γ L : ℝ) (R : Tables k (Bits u)) : Prop :=
  Full R ∧ expUnif (fun x => |density ψ R x|) = 1 ∧
  ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
    let F := fun x => f.eval (flatten x)
    (expUnif fun x => |density ψ R x| * boolInd (F x == H (output R x))) < 1 / 2 + γ ∧
    F ≠ fun x => H (output R x)

theorem budget_mono (hc : 0 ≤ c) (hd : 0 ≤ δ) (h : δ * k ≤ D) :
    leafBudget (c * δ ^ 2) k u ≤ budget c D k u := by
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (le_max_left _ _))
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hc

theorem Hard.lowAgreement {R : Tables k (Bits u)} (hc : 0 ≤ c) (hd : 0 ≤ δ) (h : δ * k ≤ D)
    (ha : Hard H ψ (1 - γ) γ (budget c D k u) R) :
    LowAgreement H ψ γ (leafBudget (c * δ ^ 2) k u) R := by
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro f hf
  obtain ⟨_, he, hn⟩ := ha.2.2 f (hf.trans (budget_mono hc hd h))
  refine ⟨?_, hn⟩
  let F := fun x => f.eval (flatten x)
  have hid (x) : |density ψ R x| * boolInd (F x == H (output R x)) +
      |density ψ R x| * boolInd (F x != H (output R x)) = |density ψ R x| := by
    cases F x <;> cases H (output R x) <;> simp [boolInd]
  have hh := congrArg expUnif (funext hid)
  rw [expUnif_add, ha.2.1] at hh
  change (1 - γ - γ) / 2 < error H ψ R F at he
  unfold error at he
  change expUnif (fun x => |density ψ R x| * boolInd (F x == H (output R x))) < _
  linarith

theorem linear_degree_range (hδ : 0 < δ) (h1 : δ ≤ 1) (D₀ : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, let m := ⌊δ * k⌋₊
    1 ≤ m ∧ D₀ ≤ 2 * m ∧ δ * k ≤ (2 * m : ℕ) ∧ (m : ℝ) ≤ δ * k ∧ 1 ≤ k := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((D₀ + 2 : ℝ) / δ)
  refine ⟨k₀, fun k hk => ?_⟩
  have hh := (div_lt_iff₀ hδ).mp (hk₀.trans_le (Nat.cast_le.mpr hk))
  have hs := Nat.lt_floor_add_one (δ * k)
  have hl := Nat.floor_le (show 0 ≤ δ * k by positivity)
  have hpos : (1 : ℝ) ≤ ⌊δ * k⌋₊ := by linarith [Nat.cast_nonneg (α := ℝ) D₀]
  refine ⟨by exact_mod_cast hpos, ?_, ?_, hl, ?_⟩
  · exact_mod_cast (show (D₀ : ℝ) ≤ 2 * (⌊δ * k⌋₊ : ℝ) by linarith)
  · push_cast; linarith
  · exact_mod_cast hpos.trans (hl.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h1))

end FormulaComposition.Smooth
