module

public import RankProduct
public import ShellAggregate

@[expose] public section

namespace VectorScores.Circuit

variable {I D B : Type*} [Fintype I] [Fintype D] [Fintype B] {ℓ r : ℕ}

/-- Translate a binary rank budget for joint equality into a ball inequality. -/
theorem joint_ball_cost (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (N : Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (P : B → Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (table : (B → ZMod 2) × (D → ZMod 3) → ZMod 2) (offset : ZMod 2)
    (hex : ∀ z x y, table (N.jointColor P z x y) = offset + ballMode r z x y)
    (cost : ℕ) (bound : ∀ j l,
      (Matrix.of fun x y => if N.jointColor P j x y = N.jointColor P l x y
        then (1 : ZMod 2) else 0).rank ≤ 3 ^ Fintype.card D * cost) :
    (2 / (1 + (r : ℝ) / ℓ)) ^ r ≤
      (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) * cost := by
  classical
  have h := shell_aggregate (K := 3 ^ Fintype.card D * cost)
    hℓ hr (fun U => N.jointColor P (shellWord U)) (by
      intro U V _ _ x y heq
      have he := congrArg table heq
      rw [hex, hex] at he
      exact add_left_cancel he)
    (fun U V _ _ => bound (shellWord U) (shellWord V))
  refine h.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, two_mul (Fintype.card D), pow_add]
  ring

/-- A joint decoder computing a translated Hamming ball pays the product bound even
when each binary circuit has its own middle gates. No condition on reached columns. -/
theorem joint_ball_bound (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (N : Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (P : B → Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (table : (B → ZMod 2) × (D → ZMod 3) → ZMod 2) (offset : ZMod 2)
    (hex : ∀ z x y, table (N.jointColor P z x y) = offset + ballMode r z x y) :
    (2 / (1 + (r : ℝ) / ℓ)) ^ r ≤
      (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
        ∏ i, (2 * ((P i).odd.card : ℝ) + 1) := by
  simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    N.joint_ball_cost hℓ hr P table offset hex (∏ i, (2 * (P i).odd.card + 1))
      (N.joint_equality_rank P)

/-- Theorem 7, product branch at the manuscript radius. -/
theorem joint_sixteenth_bound (hℓ : 0 < ℓ) (hscale : ℓ = 16 * r)
    (N : Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (P : B → Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (table : (B → ZMod 2) × (D → ZMod 3) → ZMod 2) (offset : ZMod 2)
    (hex : ∀ z x y, table (N.jointColor P z x y) = offset + ballMode r z x y) :
    (32 / 17 : ℝ) ^ r ≤
      (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
        ∏ i, (2 * ((P i).odd.card : ℝ) + 1) := by
  have ratio : (r : ℝ) / ℓ = 1 / 16 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    rw [hscale, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h := N.joint_ball_bound hℓ (by omega : r ≤ ℓ) P table offset hex
  rw [ratio, show (2 : ℝ) / (1 + 1 / 16) = 32 / 17 by norm_num] at h
  exact h

end VectorScores.Circuit
