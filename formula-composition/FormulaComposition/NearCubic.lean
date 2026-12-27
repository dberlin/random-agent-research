module

public import FormulaComposition.Canonical
public import FormulaComposition.ExplicitHardness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Real Explicit

/-- Theorem 9. `Explicit.family` is the one canonical power-basis function,
not a family selected using any of the approximation, shrinkage or bias
hypotheses. Its uniform operation bound is `Explicit.polynomial_evaluation`.
The same threshold works for all accuracies in the stated interval. -/
theorem explicit_near_cubic (wang : Wang) (cu : CarlitzUchiyama) (tal : TalShrinkage) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ f : RawFormula (Fin n), (∀ x, f.eval x = family n x) →
        c₂ * ((n : ℝ) ^ 3 / (log n * log (log n))) < f.leaves) ∧
      ∀ ε : ℝ, (n : ℝ) ^ (-c₁) ≤ ε → ε < 1 / 2 → ∀ f : RawFormula (Fin n),
        (f.leaves : ℝ) ≤ c₃ * target n ε →
          expUnif (fun x => boolInd (f.eval x == family n x)) < 1 / 2 + ε := by
  obtain ⟨C, hC, ha⟩ := wang (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T, hT, ht⟩ := tal
  have hc := accuracy_positive hC
  have hC0 : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have hsize : 0 < sizeConstant C T := by unfold sizeConstant; positivity
  have hlog : 0 < log (2 / (1 / 4)) := log_pos (by norm_num)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (exp (max (largeLog C T) (log 4 / accuracyExponent C)))
  refine ⟨accuracyExponent C, sizeConstant C T * (1 / 4 / log (2 / (1 / 4)) ^ 2),
    sizeConstant C T, hc, by positivity, hsize, n₀, fun n hnn => ?_⟩
  have hn' := hn₀.trans_le (Nat.cast_le.mpr hnn)
  have hn := (exp_pos _).trans hn'
  have hh := (lt_log_iff_exp_lt hn).mpr hn'
  have hl := (le_max_left _ _).trans hh.le
  have hl' := (largeLog_bounds hC hT hl).1
  obtain ⟨hql, hqu⟩ := width_bounds (n := n) (by linarith)
  have hq1 : 1 ≤ width n := by
    have hu := mul_le_of_le_one_right (Nat.cast_nonneg (width n)) log_two_bounds.2
    exact_mod_cast (show (1 : ℝ) ≤ width n by linarith)
  have hq : width n ≠ 0 := Nat.ne_of_gt hq1
  have hbits := (enough_bits hn hl').1
  have h64 : 64 * width n ≤ n := by exact_mod_cast (show 64 * (width n : ℝ) ≤ n by linarith)
  obtain ⟨ht1, hm16, _⟩ := split_bounds hq1 h64
  let : NeZero (keyLength n) := ⟨Nat.ne_of_gt ht1⟩
  let : NeZero (blockLength n) := ⟨by omega⟩
  let : CharP (AdjoinRoot (modulus hq)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have havg (ε : ℝ) (he : (n : ℝ) ^ (-accuracyExponent C) ≤ ε) (hu : ε < 1 / 2)
      (f : RawFormula (Fin n)) (hf : (f.leaves : ℝ) ≤ sizeConstant C T * target n ε) :
      expUnif (fun x => boolInd (f.eval x == family n x)) < 1 / 2 + ε := by
    rw [family, dite_eq_left hq]
    exact explicit_average (chart hq) (layout n) cu hC ha hT ht hn hl rfl rfl rfl he hu f hf
  refine ⟨?_, havg⟩
  intro f hf
  by_contra! hlow
  have he : (n : ℝ) ^ (-accuracyExponent C) ≤ 1 / 4 := by
    rw [← log_le_log_iff (by positivity) (by norm_num), log_rpow hn, log_div one_ne_zero
      (by norm_num), log_one]
    linarith [(div_le_iff₀ hc).mp ((le_max_right _ _).trans hh.le)]
  have hc' := havg (1 / 4) he (by norm_num) f (by rwa [target, ← mul_assoc])
  simp only [hf, beq_self_eq_true, boolInd, ite_true, expUnif_const] at hc'
  norm_num at hc'

end FormulaComposition
