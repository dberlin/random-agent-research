module

public import DenseHCCircuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace DenseHC
open Filter

def bits (w : ℕ) := 2 ^ w * (2 * w)

/-- External element-distinctness inequality, specialized to full binary gates. -/
def EDLower (σ : ℝ) : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ s : ℕ,
    HasCircuit (Distinct (I := Fin (2 ^ w)) (B := Fin (2*w))) s →
    (bits w : ℝ) * (w : ℝ) ^ σ < 18 * s + 6 * bits w + 12

private theorem two_growth (w : ℕ) : w < 2 ^ w := by
  induction w with
  | zero => decide
  | succ w ih => rw [pow_succ]; omega

private theorem fit_scale (K w₀ n : ℕ) (hK : 1 ≤ K) (hw : K ≤ w₀)
    (hn : K * bits w₀ ≤ n ^ 2) :
    ∃ w ≥ w₀, K * bits w ≤ n ^ 2 ∧ n ^ 2 < 4 * K * bits w ∧ Nat.log 2 n ≤ 5 * w := by
  have big : ∃ j, n ^ 2 < K * bits (w₀ + j) := by
    refine ⟨n ^ 2, ?_⟩
    have pos : 1 ≤ 2 * (w₀ + n ^ 2) := by omega
    have lt := two_growth (w₀ + n ^ 2)
    calc
      n ^ 2 < 2 ^ (w₀ + n ^ 2) := by omega
      _ = 1 * (2 ^ (w₀ + n ^ 2) * 1) := by simp
      _ ≤ K * bits (w₀ + n ^ 2) := by unfold bits; gcongr
  have hi := Nat.find_spec big
  cases hj : Nat.find big with
  | zero => rw [hj, Nat.add_zero] at hi; omega
  | succ j =>
    have lo := Nat.find_min big (show j < Nat.find big by omega)
    let w := w₀ + j
    have hw' : 1 ≤ w := by unfold w; omega
    rw [hj, Nat.add_succ] at hi
    change n ^ 2 < K * bits (w + 1) at hi
    refine ⟨w, Nat.le_add_right _ _, Nat.le_of_not_gt lo, ?_, ?_⟩
    · apply lt_of_lt_of_le hi
      have rat : bits (w + 1) ≤ 4 * bits w := by
        unfold bits
        rw [pow_succ, mul_assoc]
        calc
          _ ≤ 2 ^ w * (4 * (2 * w)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by rw [mul_left_comm]
      rw [mul_comm 4 K, mul_assoc K]
      exact Nat.mul_le_mul_left _ rat
    · have hk : K ≤ 2 ^ w := le_trans (by unfold w; omega : K ≤ w) (two_growth w).le
      have hb : 2 * (w + 1) ≤ 2 ^ (w + 1) := by rw [pow_succ]; have := two_growth w; omega
      have hv : n < 2 ^ (5 * w) := by
        calc
          n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
          _ < K * bits (w + 1) := hi
          _ ≤ 2 ^ w * (2 ^ (w + 1) * 2 ^ (w + 1)) := by unfold bits; gcongr
          _ ≤ 2 ^ (5 * w) := by
            rw [← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right (by decide) (by omega)
      have base : 0 < w₀ := hK.trans hw
      have npos : 0 < n ^ 2 := lt_of_lt_of_le (by unfold bits; positivity) hn
      have nz : n ≠ 0 := by
        intro h
        simp [h] at npos
      exact (Nat.log_lt_of_lt_pow nz hv).le

/-- Keep the width witness, so density and cost refer to the same reduction. -/
theorem transfer_at_scale {σ : ℝ} (hσ : 0 < σ) (ed : EDLower σ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ w : ℕ, 1 ≤ w ∧ K * bits w ≤ n ^ 2 ∧
      n ^ 2 < 4 * K * bits w ∧ ∀ s : ℕ,
      HasCircuit (Distinct (I := Fin (2 ^ w)) (B := Fin (2*w))) (s+1) →
      c * (n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ σ ≤ s := by
  have limit : Tendsto (fun w : ℕ => (w : ℝ) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  obtain ⟨w₀, bound⟩ := eventually_atTop.1
    (((eventually_ge_atTop K).and ed).and (limit.eventually (eventually_ge_atTop 72)))
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (144 * K * (5 : ℝ) ^ σ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K * bits w₀)] with n hn
  obtain ⟨w, hw, fit, area, lg⟩ := fit_scale K w₀ n hK (bound w₀ le_rfl).1.1
    (hn.trans (Nat.le_self_pow (by decide) n))
  obtain ⟨⟨kw, lower⟩, large⟩ := bound w hw
  refine ⟨w,hK.trans kw,fit,area,?_⟩
  intro s hs
  have B := lower (s+1) hs
  have one : (1 : ℝ) ≤ bits w := by
    have pw : 0 < w := hK.trans kw
    have pos : 0 < bits w := by unfold bits; positivity
    exact_mod_cast pos
  have save : (bits w : ℝ) * (w : ℝ) ^ σ ≤ 36 * s := by
    push_cast at B
    change (72 : ℝ) ≤ (w : ℝ) ^ σ at large
    nlinarith [mul_le_mul_of_nonneg_left large (by positivity : (0 : ℝ) ≤ bits w)]
  have ar : (n : ℝ) ^ 2 ≤ 4 * K * bits w := by exact_mod_cast area.le
  have logbound : (Nat.log 2 n : ℝ) ^ σ ≤ (5 : ℝ) ^ σ * (w : ℝ) ^ σ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Nat.cast_nonneg w)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lg) hσ.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 144 * K * (5 : ℝ) ^ σ)).2
  calc
    _ ≤ 4 * (K : ℝ) * bits w * ((5 : ℝ) ^ σ * (w : ℝ) ^ σ) := by gcongr
    _ = (4 * K * (5 : ℝ) ^ σ) * ((bits w : ℝ) * (w : ℝ) ^ σ) := by ring
    _ ≤ 4 * (K : ℝ) * (5 : ℝ) ^ σ * (36 * s) := by gcongr
    _ = _ := by ring

/-- The projection need only be available whenever K·L ≤ n². Interpolation uses
integer binary logarithms. The exponent is unchanged, not merely positive. -/
theorem transfer_rate {σ : ℝ} (hσ : 0 < σ) (ed : EDLower σ) {K : ℕ} (hK : 1 ≤ K)
    {cost : ℕ → ℕ → Prop}
    (project : ∀ w n : ℕ, 1 ≤ w → K * bits w ≤ n ^ 2 → ∀ s, cost n s →
      HasCircuit (Distinct (I := Fin (2 ^ w)) (B := Fin (2*w))) (s+1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, cost n s →
      c * (n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ σ ≤ s := by
  obtain ⟨c,hc,h⟩ := transfer_at_scale hσ ed hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨w,hw,fit,_,lower⟩ := hn
  exact fun s hs => lower s (project w n hw fit s hs)

end DenseHC
