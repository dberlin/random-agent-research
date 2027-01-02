module

public import ExteriorC14Arithmetic
public import ChartPi
import all ExteriorBase

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Exterior.C14 Exterior.Diagonal Real

/- The initial moments require only Wallis products, a bound on π and
rational square comparisons. The check works with either parity. -/
def wallisAt (p : ℚ) : ℕ → ℚ
  | 0 => p/2
  | 1 => 1
  | j+2 => ((j:ℚ)+1)/(j+2)*wallisAt p j

def piLo : ℚ := ChartPi.numerator / (2:ℚ)^2304
def piHi : ℚ := (ChartPi.numerator+1) / (2:ℚ)^2304

private lemma bracket (k : ℕ) :
    0 ≤ (wallisAt piLo k : ℝ) ∧ (wallisAt piLo k : ℝ) ≤ W k ∧ W k ≤ (wallisAt piHi k : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have hp := ChartPi.bound
    simp only [wallisAt,piLo,piHi,W,pow_zero,intervalIntegral.integral_const,smul_eq_mul,
      sub_zero,mul_one]
    push_cast
    exact ⟨by positivity,div_le_div_of_nonneg_right hp.1 (by norm_num),
      div_le_div_of_nonneg_right hp.2 (by norm_num)⟩
  | one => simp [wallisAt,W]
  | more k h _ =>
    rw [wallisAt,wallisAt,W_step]
    push_cast
    exact ⟨mul_nonneg (by positivity) h.1,mul_le_mul_of_nonneg_left h.2.1 (by positivity),
      mul_le_mul_of_nonneg_left h.2.2 (by positivity)⟩

def seedTest (n k : ℕ) (u e : ℚ) : Prop :=
  0 ≤ u-e ∧ 0 ≤ u+e ∧ (u-e)^2 ≤ n*(wallisAt piLo k)^2 ∧ n*(wallisAt piHi k)^2 ≤ (u+e)^2

instance (n k : ℕ) (u e : ℚ) : Decidable (seedTest n k u e) := by unfold seedTest; infer_instance

lemma seed_bound {n k j : ℕ} {u e : ℚ} (hn : 0 < n) (hk : n+j = k+2)
    (h : seedTest n k u e) : |moment n 0 j 0 - u| ≤ (e:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h₀,hl,hu⟩ := bracket k
  obtain ⟨_,hp,ha,hb⟩ := h
  have hlo : (u:ℝ)-e ≤ √n * (wallisAt piLo k : ℝ) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) h₀)
    rw [mul_pow,sq_sqrt hn'.le]
    exact_mod_cast ha
  have hhi : √n * (wallisAt piHi k : ℝ) ≤ (u:ℝ)+e := by
    apply le_of_sq_le_sq _ (by exact_mod_cast hp)
    rw [mul_pow,sq_sqrt hn'.le]
    exact_mod_cast hb
  rw [wallis hn' hk,abs_le]
  exact ⟨by linarith only [hlo.trans (mul_le_mul_of_nonneg_left hl (sqrt_nonneg (n:ℝ)))],
    by linarith only [(mul_le_mul_of_nonneg_left hu (sqrt_nonneg (n:ℝ))).trans hhi]⟩

def mass₀ : ℚ := 2047596030378826915670556398719570520842819372551769818439459 / 2^200
def mass₁ : ℚ := 2024972742090171418938406394812062281023976917085612528700081 / 2^200

theorem seeds : Seeds 46 mass₀ mass₁ (1/2^200) :=
  ⟨seed_bound (k := 44) (by decide) rfl (by decide +kernel),
   seed_bound (k := 45) (by decide) rfl (by decide +kernel)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
