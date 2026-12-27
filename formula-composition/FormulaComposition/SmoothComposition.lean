module

public import FormulaComposition.DualHardness
public import FormulaComposition.DualRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real Finset
open scoped Classical

theorem even_bits {u : ℕ} (hu : 1 ≤ u) : Even (Fintype.card (Bits u)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  simp [Bits, pow_succ]

/-- Theorem 3. The balanced estimate has no k/D restriction. The same
leaf constant works for every δ in the unrestricted statement. The
exception exponents are explicit functions only of C and (if needed) δ. -/
theorem smooth_composition (wang : Wang) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (hη' : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ D₀ u₀ : ℕ, ∀ k D u : ℕ, D₀ ≤ D → D ≤ k → u₀ ≤ u →
      ∀ (γ : ℝ) (H : Bits k → Bool) (ψ : Bits k → ℝ), η < γ → Dual D C γ H ψ →
      (prob (fun w : Fin k → Fair (Bits u) =>
        ¬ Hard H ψ γ η (budget c D k u) (draw Subtype.val w)) ≤
          exp (-rate (2 * C + 2) * D * 2 ^ u)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ * k ≤ D →
        (k : ℝ) ≤ (2 : ℝ) ^ (cutoff (2 * C + 2) δ * (2 : ℝ) ^ u) →
        prob (fun R : Tables k (Bits u) => ¬ Hard H ψ γ η (budget c D k u) R) ≤
          exp (-cutoff (2 * C + 2) δ * 2 ^ u)) := by
  let B := 2 * C + 2
  let a := tilt B
  have ha := tilt_pos B
  have hb : 8 * a = exp (-(2 * B + 6) - 1) := by unfold a tilt; ring
  obtain ⟨K, hK, hw⟩ := wang (η / 4) (by positivity) (by linarith)
  have hK0 : 0 < K := by linarith
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max (4096 * K) (8 / η))
  obtain ⟨u₀, hu₀⟩ := scale_threshold B
  refine ⟨a ^ 2 / (6 * 4096 ^ 2 * K ^ 2), by unfold a; positivity, D₀, u₀, ?_⟩
  intro k D u hD hdk hu γ H ψ he hψ
  have hh := hD₀.trans_le (Nat.cast_le.mpr hD)
  have hdK := (le_max_left _ _).trans hh.le
  have hdη := (le_max_right _ _).trans hh.le
  have hd2 : 2 ≤ D := by exact_mod_cast (show (2 : ℝ) ≤ D by linarith)
  obtain ⟨hu1, hn4, hn⟩ := hu₀ u hu
  have hcard : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  constructor
  · have hev := even_bits hu1
    let _ := fair_nonempty hev
    have hr := fair_rowBound hev ha (by rwa [hcard])
    have hf := dual_hardness hw hK hη he hr ha hC hb (by omega) (k := k) (by omega) hu1
      (by linarith) hdη hn hψ
    refine le_trans (prob_mono ?_) (hf.trans (le_of_eq ?_))
    · intro w hbad
      exact ⟨Balanced.regular (fun i => (w i).property) D, hbad⟩
    · unfold rate B; congr 1; ring
  · intro δ hδ hδ' hd hku
    have hr := uniform_rowBound (X := Bits u) (a := tilt B) (by rw [hcard]; unfold B at hn; linarith)
    apply unrestricted_failure hδ hδ' hd (by omega) (by omega) hku
    exact dual_hardness hw hK hη he hr ha hC hb (by omega) (by omega) hu1 (by linarith) hdη hn hψ

end FormulaComposition.Smooth
