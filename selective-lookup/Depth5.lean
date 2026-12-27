module

public import Depth5Core
public import Depth5Numerics

/-!
# Theorem 1 at depth five
-/

@[expose] public section

namespace SelectiveLookup

open Finset

/-- **Theorem 1, depth five.** -/
theorem theorem1_depth5 : Theorem1Depth5 := by
  intro ε η c₀ C₀ hε hε1 hη hη1 hc₀ hC₀ q hq
  obtain ⟨ζ, hζ, lam, m, δ, γ, β, Γ, hlam, hm0, hm1, hδ, hδ1, hγ, hβ, hβ1, b₀, hnum⟩ :=
    depth5_numerics ε η c₀ C₀ hε hε1 hη hη1 hc₀ hC₀ q hq
  refine ⟨ζ, hζ, 1, one_pos, b₀, ?_⟩
  intro b hb B hB1 hB2 C hC hCq hL hW
  obtain ⟨hb1, hBpos, hu, huv, hD0, hdef, hs⟩ :=
    hnum b hb B hB1 hB2 _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ rfl
  set a := Nat.clog 2 b with ha
  set Jn := Nat.log 8 ⌊(b : ℝ) ^ ε / (80 * a)⌋₊ + 1 with hJn
  have hT : (range Jn).Nonempty := ⟨0, by simp [hJn]⟩
  have hdis : ∀ s ∈ range Jn, ∀ s' ∈ range Jn, s < s' →
      2 ^ (20 * a * 8 ^ s + 4 * a) ≤ 2 ^ (20 * a * 8 ^ s' / 3) := by
    intro s _ s' _ hss
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 8 ^ (s + 1) ≤ 8 ^ s' := Nat.pow_le_pow_right (by norm_num) hss
    have h2 : 1 ≤ 8 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 20 * a * (8 * 8 ^ s) ≤ 20 * a * 8 ^ s' := by
      rw [pow_succ, mul_comm (8 ^ s) 8] at h1
      exact Nat.mul_le_mul_left _ h1
    have h4 : 20 * a * 1 ≤ 20 * a * 8 ^ s := Nat.mul_le_mul_left _ h2
    have h5 : 20 * a * (8 * 8 ^ s) = 8 * (20 * a * 8 ^ s) := by ring
    rw [h5] at h3
    generalize 20 * a * 8 ^ s = x at h3 h4 ⊢
    generalize 20 * a * 8 ^ s' = y at h3 ⊢
    omega
  obtain ⟨s, hsT, hmed⟩ := Wires5.exists_med_le C (range Jn)
    (fun s => 2 ^ (20 * a * 8 ^ s / 3)) (fun s => 2 ^ (20 * a * 8 ^ s + 4 * a)) hdis hT
  rw [card_range] at hmed
  have hadd := Wires5.outWires_add C
  have hW0 : C.outWires 0 ≤ C.wires := by omega
  have hmed' : (medWires C (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a)) +
      medOut C (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a))) * Jn ≤ C.wires := by
    omega
  obtain ⟨hΓ, hD, hθ, hbud, hsum⟩ :=
    hs s hsT C.wires (C.outWires 0) _ _ hW hW0 hmed' _ _ _ rfl rfl rfl
  have hcore := depth5_core C hC q hCq hb1 hBpos (20 * a * 8 ^ s) _ _
    (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a)) _ _ hu huv (by positivity)
    hδ hδ1 hγ hβ hβ1 hlam hm0 hm1 hD0 hdef hΓ hD hθ hL hbud
  exact hcore.trans hsum
