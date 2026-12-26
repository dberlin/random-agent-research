module

public import ShellDiagonal
public import ShellMoment

@[expose] public section

namespace VectorScores

open Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Count ordered collisions by summing squared fiber sizes. -/
private theorem shell_cauchy {α : Type*} (S : Finset α) (f : α → C) :
    (S.card : ℝ) ^ 2 ≤ (Fintype.card C : ℝ) *
      ∑ U ∈ S, ∑ V ∈ S, if f U = f V then (1 : ℝ) else 0 := by
  let n (c : C) : ℝ := ((S.filter fun V => f V = c).card : ℝ)
  have total : ∑ c, n c = (S.card : ℝ) := by
    simpa [n] using sum_fiberwise S f (fun _ => (1 : ℝ))
  have pairs : (∑ U ∈ S, ∑ V ∈ S, if f U = f V then (1 : ℝ) else 0) =
      ∑ c, n c ^ 2 := by
    rw [← sum_fiberwise S f (fun U => ∑ V ∈ S, if f U = f V then (1 : ℝ) else 0)]
    refine sum_congr rfl fun c _ => ?_
    rw [sq, show n c * n c = ∑ _U ∈ S.filter (fun U => f U = c), n c by
      rw [sum_const, nsmul_eq_mul]]
    refine sum_congr rfl fun U hU => ?_
    simp_rw [(mem_filter.mp hU).2, eq_comm (a := c), sum_boole]
    rfl
  rw [pairs, ← total]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1 : ℝ)) n

variable {ℓ r K : ℕ}

/-- Theorem 7 on a finite shell. Equality of the full scores need only imply
agreement of the two ball outputs at the same input. -/
theorem shell_aggregate (hℓ : 0 < ℓ) (hr : r ≤ ℓ)
    (F : Finset (Fin ℓ) → BitWord ℓ → BitWord ℓ → C)
    (hcorrect : ∀ U V : Finset (Fin ℓ), U.card = r → V.card = r → ∀ x y,
      F U x y = F V x y → ballMode r (shellWord U) x y = ballMode r (shellWord V) x y)
    (hrank : ∀ U V : Finset (Fin ℓ), U.card = r → V.card = r →
      (Matrix.of fun x y => if F U x y = F V x y then (1 : ZMod 2) else 0).rank ≤ K) :
    (2 / (1 + (r : ℝ) / ℓ)) ^ r ≤ (Fintype.card C : ℝ) * K := by
  let S := (univ : Finset (Fin ℓ)).powersetCard r
  have hS : 0 < (S.card : ℝ) := by
    simp only [S, card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hr
  let hit (U V : Finset (Fin ℓ)) (x : BitWord ℓ) : ℝ := if F U x x = F V x x then 1 else 0
  have upper (U : Finset (Fin ℓ)) (hu : U ∈ S) (V : Finset (Fin ℓ)) (hv : V ∈ S) :
      ∑ x, hit U V x ≤ (K : ℝ) * 2 ^ (ℓ - r) * 2 ^ (U ∩ V).card := by
    have hU := (mem_powersetCard.mp hu).2
    have hV := (mem_powersetCard.mp hv).2
    let M := Matrix.of fun x y => if F U x y = F V x y then (1 : ZMod 2) else 0
    have diag := shell_diagonal_bound hU hV M (fun x y h => by
      simp [M, mt (hcorrect U V hU hV x y) h])
    have bound := diag.trans (Nat.mul_le_mul_right _ (hrank U V hU hV))
    have he : ℓ - (U \ V).card = ℓ - r + (U ∩ V).card := by
      have := card_sdiff_add_card_inter U V
      omega
    simp [M, he, pow_add, ← mul_assoc] at bound
    unfold hit
    rw [sum_boole]
    exact_mod_cast bound
  have moment : ∑ U ∈ S, ∑ V ∈ S, (2 : ℝ) ^ (U ∩ V).card ≤
      (S.card : ℝ) ^ 2 * (1 + (r : ℝ) / ℓ) ^ r := by
    simpa only [card_univ, Fintype.card_fin] using
      shell_moment (univ : Finset (Fin ℓ)) r (by simpa using hℓ)
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ (ℓ - r) * (S.card : ℝ) ^ 2 by positivity)).mp
  calc
    _ = ∑ _x : BitWord ℓ, (S.card : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm, ← pow_add,
        Nat.sub_add_cancel hr]
    _ ≤ ∑ x, (Fintype.card C : ℝ) * ∑ U ∈ S, ∑ V ∈ S, hit U V x :=
      sum_le_sum fun x _ => shell_cauchy S (fun U => F U x x)
    _ = (Fintype.card C : ℝ) * ∑ U ∈ S, ∑ V ∈ S, ∑ x, hit U V x := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ (Fintype.card C : ℝ) * ∑ U ∈ S, ∑ V ∈ S,
          (K : ℝ) * 2 ^ (ℓ - r) * 2 ^ (U ∩ V).card := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun U hu => sum_le_sum (upper U hu)) (by positivity)
    _ ≤ (Fintype.card C : ℝ) * ((K : ℝ) * 2 ^ (ℓ - r) *
          ((S.card : ℝ) ^ 2 * (1 + (r : ℝ) / ℓ) ^ r)) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moment (by positivity)) (by positivity)
    _ = _ := by ring

end VectorScores
