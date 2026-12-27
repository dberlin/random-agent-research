module

public import Thm12_Maps

/-!
# Theorem 12: the map of one scale

`Thm12.map_scale` instantiates `Thm12.gen_map12` at the numbers of one scale:
with `M` inputs of the layer below, a scale parameter `L` (`= b^σ`) and a
constant `c₁`,

`v = ⌈c₁ M / L^(3/4)⌉`, `K = ⌈v L^(3/2) / M⌉`, `T = ⌈M / L⌉`, `W = ⌈M / L^1.3⌉`,

and the hypotheses of `gen_map12` are five inequalities in `M`, `L`, `n`, `γ`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (wt)

/-- The width of one scale. -/
def vS (c₁ M L : ℝ) : ℕ := ⌈c₁ * M / L ^ (3 / 4 : ℝ)⌉₊

/-- The number of samples of one scale. -/
def KS (c₁ M L : ℝ) : ℕ := ⌈(vS c₁ M L : ℝ) * L ^ (3 / 2 : ℝ) / M⌉₊

/-- The weight cap of one scale. -/
def TS (M L : ℝ) : ℕ := ⌈M / L⌉₊

/-- The weight floor of one scale. -/
def WS (M L : ℝ) : ℕ := ⌈M / L ^ (1.3 : ℝ)⌉₊

theorem vS_ge (c₁ M L : ℝ) : c₁ * M / L ^ (3 / 4 : ℝ) ≤ (vS c₁ M L : ℝ) := Nat.le_ceil _

theorem TS_ge (M L : ℝ) : M / L ≤ (TS M L : ℝ) := Nat.le_ceil _

theorem TS_lt (M L : ℝ) (h : 0 ≤ M / L) : (TS M L : ℝ) < M / L + 1 :=
  Nat.ceil_lt_add_one h

theorem WS_ge (M L : ℝ) : M / L ^ (1.3 : ℝ) ≤ (WS M L : ℝ) := Nat.le_ceil _

theorem WS_lt (M L : ℝ) (h : 0 ≤ M / L ^ (1.3 : ℝ)) :
    (WS M L : ℝ) < M / L ^ (1.3 : ℝ) + 1 := Nat.ceil_lt_add_one h

theorem KS_ge (c₁ M L : ℝ) : (vS c₁ M L : ℝ) * L ^ (3 / 2 : ℝ) / M ≤ (KS c₁ M L : ℝ) :=
  Nat.le_ceil _

/-- **The map of one scale.** -/
theorem map_scale (n : ℕ) (c₁ M L γ : ℝ) (hγ : 0 < γ) (hM : 0 < M) (hL : 1 ≤ L)
    (hc₁ : 0 < c₁)
    (h64 : 64 * (M / L + 1) + 1 ≤ c₁ * M / L ^ (3 / 4 : ℝ))
    (hWT : M / L ^ (1.3 : ℝ) + 1 ≤ M / L)
    (hW1 : 1 ≤ M / L ^ (1.3 : ℝ))
    (hpow : 2 ^ 47 * ((n : ℝ) + (M / L + 1)) * (M / L + 1) ^ 3 ≤ (c₁ * M / L ^ (3 / 4 : ℝ)) ^ 4)
    (hmean : Real.exp (-(16 * L ^ (0.2 : ℝ))) ≤ γ / 2)
    (hunion : Real.exp (M / L + 1) * (((n : ℝ) + (M / L + 1)) / (M / L)) ^ (TS M L) *
      (2 * Real.exp (-(c₁ * M / L ^ (3 / 4 : ℝ) * γ ^ 2 / 8))) < 1) :
    ∃ (f : Fin n → Fin 16 → Fin (vS c₁ M L)) (h : Fin (vS c₁ M L) → Fin (KS c₁ M L) →
      Fin (vS c₁ M L)),
      ∀ X : Fin n → Bool, WS M L ≤ wt X → wt X ≤ TS M L →
        |(∑ p : Fin (vS c₁ M L), tableSign (mapVal f h X p)) / (vS c₁ M L : ℝ)| ≤ γ := by
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL
  have hML : (0 : ℝ) < M / L := div_pos hM hL0
  have hv0 : (0 : ℝ) < c₁ * M / L ^ (3 / 4 : ℝ) := by
    have : (0 : ℝ) < L ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
    positivity
  have hvge := vS_ge c₁ M L
  have hTlt := TS_lt M L hML.le
  have hTge := TS_ge M L
  have hWge := WS_ge M L
  have hWlt := WS_lt M L (by positivity)
  -- `1 ≤ v`
  have hv1 : 1 ≤ vS c₁ M L := by
    by_contra h
    have h0 : vS c₁ M L = 0 := by omega
    rw [h0] at hvge
    simp only [Nat.cast_zero] at hvge
    linarith
  -- `64 T ≤ v`
  have h64' : 64 * TS M L ≤ vS c₁ M L := by
    have h1 : (64 * TS M L : ℝ) ≤ (vS c₁ M L : ℝ) := by
      calc (64 * TS M L : ℝ) ≤ 64 * (M / L + 1) := by nlinarith
        _ ≤ c₁ * M / L ^ (3 / 4 : ℝ) := by linarith
        _ ≤ (vS c₁ M L : ℝ) := hvge
    exact_mod_cast h1
  -- `1 ≤ W ≤ T`
  have hW1' : 1 ≤ WS M L := by
    have : (1 : ℝ) ≤ (WS M L : ℝ) := le_trans hW1 hWge
    exact_mod_cast this
  have hWT' : WS M L ≤ TS M L := by
    have : (WS M L : ℝ) ≤ (TS M L : ℝ) := by linarith
    exact_mod_cast this
  -- the fourth-power condition
  have hcond : 2 ^ 47 * ((n : ℝ) + TS M L) * (TS M L : ℝ) ^ 3 ≤ (vS c₁ M L : ℝ) ^ 4 := by
    refine le_trans ?_ (le_trans hpow (pow_le_pow_left₀ hv0.le hvge 4))
    have h1 : (TS M L : ℝ) ≤ M / L + 1 := hTlt.le
    have h2 : (0 : ℝ) ≤ (TS M L : ℝ) := by positivity
    have h3 : ((n : ℝ) + TS M L) ≤ (n : ℝ) + (M / L + 1) := by linarith
    have h4 : (TS M L : ℝ) ^ 3 ≤ (M / L + 1) ^ 3 := pow_le_pow_left₀ h2 h1 3
    have h5 : (0 : ℝ) ≤ (n : ℝ) + TS M L := by positivity
    have h6 : (0 : ℝ) ≤ (TS M L : ℝ) ^ 3 := by positivity
    have h7 : (0 : ℝ) ≤ (2 : ℝ) ^ 47 * ((n : ℝ) + (M / L + 1)) := by positivity
    calc 2 ^ 47 * ((n : ℝ) + TS M L) * (TS M L : ℝ) ^ 3
        ≤ 2 ^ 47 * ((n : ℝ) + (M / L + 1)) * (TS M L : ℝ) ^ 3 := by
          exact mul_le_mul_of_nonneg_right (by linarith) h6
      _ ≤ 2 ^ 47 * ((n : ℝ) + (M / L + 1)) * (M / L + 1) ^ 3 := mul_le_mul_of_nonneg_left h4 h7
  -- the mean condition
  have hKW : 16 * L ^ (0.2 : ℝ) ≤ 16 * (KS c₁ M L : ℝ) * (WS M L : ℝ) / (vS c₁ M L : ℝ) := by
    have hKge := KS_ge c₁ M L
    have hvpos : (0 : ℝ) < (vS c₁ M L : ℝ) := lt_of_lt_of_le hv0 hvge
    rw [le_div_iff₀ hvpos]
    have hKnn : (0 : ℝ) ≤ (KS c₁ M L : ℝ) := by positivity
    have h1 : (vS c₁ M L : ℝ) * L ^ (3 / 2 : ℝ) / M * (M / L ^ (1.3 : ℝ)) ≤
        (KS c₁ M L : ℝ) * (WS M L : ℝ) :=
      mul_le_mul hKge hWge (by positivity) hKnn
    have h2 : (vS c₁ M L : ℝ) * L ^ (3 / 2 : ℝ) / M * (M / L ^ (1.3 : ℝ)) =
        (vS c₁ M L : ℝ) * (L ^ (3 / 2 : ℝ) / L ^ (1.3 : ℝ)) := by
      field_simp
    have h3 : L ^ (3 / 2 : ℝ) / L ^ (1.3 : ℝ) = L ^ (0.2 : ℝ) := by
      rw [← Real.rpow_sub hL0]
      norm_num
    rw [h2, h3] at h1
    nlinarith
  have hmean' : Real.exp (-(16 * (KS c₁ M L : ℝ) * (WS M L : ℝ) / (vS c₁ M L : ℝ))) ≤ γ / 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hmean
    linarith
  -- the union bound
  have hunion' : Real.exp (TS M L) * (((n : ℝ) + TS M L) / TS M L) ^ (TS M L) *
      (2 * Real.exp (-((vS c₁ M L : ℝ) * γ ^ 2 / 8))) < 1 := by
    refine lt_of_le_of_lt ?_ hunion
    have hT0 : (0 : ℝ) < (TS M L : ℝ) := lt_of_lt_of_le hML hTge
    have e1 : Real.exp (TS M L) ≤ Real.exp (M / L + 1) := Real.exp_le_exp.mpr hTlt.le
    have e2 : (((n : ℝ) + TS M L) / TS M L) ^ (TS M L) ≤
        (((n : ℝ) + (M / L + 1)) / (M / L)) ^ (TS M L) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div₀ (by positivity) (by linarith [hTlt.le]) hML hTge
    have e3 : Real.exp (-((vS c₁ M L : ℝ) * γ ^ 2 / 8)) ≤
        Real.exp (-(c₁ * M / L ^ (3 / 4 : ℝ) * γ ^ 2 / 8)) := by
      refine Real.exp_le_exp.mpr ?_
      have : c₁ * M / L ^ (3 / 4 : ℝ) * γ ^ 2 / 8 ≤ (vS c₁ M L : ℝ) * γ ^ 2 / 8 := by
        have hγ2 : (0 : ℝ) ≤ γ ^ 2 := sq_nonneg γ
        nlinarith
      linarith
    have hp1 : (0 : ℝ) ≤ Real.exp (TS M L) := (Real.exp_pos _).le
    have hp2 : (0 : ℝ) ≤ (((n : ℝ) + TS M L) / TS M L) ^ (TS M L) := by positivity
    have hp3 : (0 : ℝ) ≤ 2 * Real.exp (-((vS c₁ M L : ℝ) * γ ^ 2 / 8)) := by positivity
    refine mul_le_mul (mul_le_mul e1 e2 hp2 (Real.exp_pos _).le) (by linarith) hp3
      (by positivity)
  exact gen_map12 n (vS c₁ M L) (KS c₁ M L) (TS M L) (WS M L) γ hγ hv1 h64' hW1' hWT'
    hcond hmean' hunion'

end Thm12

end

end SelectiveLookup
