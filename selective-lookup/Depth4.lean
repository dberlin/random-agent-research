module

public import Depth4Core
public import Depth4Numerics

/-!
# Theorem 1 at depth four
-/

@[expose] public section

namespace SelectiveLookup

open Finset

/-- **Theorem 1, depth four.** -/
theorem theorem1_depth4 : Theorem1Depth4 := by
  intro ε η c₀ C₀ hε hε1 hη hη1 hc₀ hC₀ q hq
  obtain ⟨ζ, hζ, lam, m, δ, hlam, hm0, hm1, hδ, hδ1, b₀, hnum⟩ :=
    depth4_numerics ε η c₀ C₀ hε hε1 hη hη1 hc₀ hC₀ q hq
  refine ⟨ζ, hζ, 1, one_pos, b₀, ?_⟩
  intro b hb B hB1 hB2 C hC hCq hL hW
  obtain ⟨hb1, hBpos, hS, hr₀, hD0, ht, hD, hs⟩ :=
    hnum b hb B hB1 hB2 _ _ _ _ rfl rfl rfl rfl _ rfl
  set a := Nat.clog 2 b with ha
  set S := ⌊ε * b / (48 * a)⌋₊ with hSdef
  have hT : (Icc 2 S).Nonempty := ⟨2, by simp; omega⟩
  have hdis : ∀ s ∈ Icc 2 S, ∀ s' ∈ Icc 2 S, s < s' →
      2 ^ (12 * a * s + 4 * a) ≤ 2 ^ (12 * a * s' - 4 * a) := by
    intro s _ s' _ hss
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 12 * a * (s + 1) ≤ 12 * a * s' := Nat.mul_le_mul_left _ hss
    rw [Nat.mul_succ] at h1
    generalize 12 * a * s = x at h1 ⊢
    generalize 12 * a * s' = y at h1 ⊢
    omega
  obtain ⟨s, hsT, hmed⟩ := Wires4.exists_medWires_le C (Icc 2 S)
    (fun s => 2 ^ (12 * a * s - 4 * a)) (fun s => 2 ^ (12 * a * s + 4 * a)) hdis hT
  have hcard : (Icc 2 S).card = S - 1 := by rw [Nat.card_Icc]; omega
  rw [hcard] at hmed
  have hW0 : C.outWires 0 ≤ C.wires := by
    have := Wires4.outWires_add C; omega
  obtain ⟨hθ, hbud, hsum⟩ := hs s hsT C.wires (C.outWires 0) _ hW hW0 hmed _ _ _ rfl rfl rfl
  have hcore := depth4_core C hC q hCq hb1 hBpos (12 * a * s) _ (2 ^ (12 * a * s - 4 * a))
    (2 ^ (12 * a * s + 4 * a)) _ hr₀ (by positivity) hδ hδ1 hlam hm0 hm1 hD0 ht hD hθ hL hbud
  refine (hcore.trans hsum).trans (le_of_eq ?_)
  congr 1
  ring
