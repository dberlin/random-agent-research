module

public import Thm6B_Mix

/-!
# Theorem 6, linear layers: the generic random three-layer map

`GenData n a eLo S R`: a first layer of width `2^a` (`f1`), second-layer gates at the
`S` scales `2^(eLo + i)` (`f2`), and `2^a` third-layer rows with `R` repetitions (`f3`).
`GenData.row D X p` is row `p` of the map at the input `X`.

`gen_exists`: under the conditions of the three stages there is a choice for which every
input of weight `t ∈ [tlo, thi]` has `|∑_p (-1)^(row p)| ≤ 2^a ((7/8)^R + δ t)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

/-- The gate counts of the scales. -/
def gG (a eLo S : ℕ) : Fin S → ℕ := fun i => gates2 a (eLo + i)

instance (a eLo S : ℕ) (i : Fin S) : NeZero (gG a eLo S i) :=
  ⟨by unfold gG gates2; positivity⟩

/-- The data of a generic three-layer map. -/
structure GenData (n a eLo S R : ℕ) : Type where
  f1 : Fin n → Fin 16 → Fin (2 ^ a)
  f2 : (i : Fin S) → Fin (gG a eLo S i) → Fin (2 ^ (a - (eLo + i) - 1)) → Fin (2 ^ a)
  f3 : Fin (2 ^ a) → Ω3 R (gG a eLo S)

namespace GenData

variable {n a eLo S R : ℕ} (D : GenData n a eLo S R)

/-- The second-layer gate values. -/
def od (X : Fin n → Bool) (i : Fin S) (g : Fin (gG a eLo S i)) : Bool :=
  odd2 (D.f2 i g) (z1 D.f1 X)

/-- The rows. -/
def row (X : Fin n → Bool) (p : Fin (2 ^ a)) : Bool := row3 D.od (D.f3 p) X

end GenData

theorem scale_of_weight (eLo S w : ℕ) (hS : 1 ≤ S) (hlo : 2 ^ eLo ≤ w) (hhi : w ≤ 2 ^ (eLo + S)) :
    ∃ i : Fin S, 2 ^ (eLo + i) ≤ w ∧ w ≤ 2 * 2 ^ (eLo + i) := by
  have hw0 : w ≠ 0 := by
    have := Nat.one_le_two_pow (n := eLo)
    omega
  by_cases hl : Nat.log 2 w ≤ eLo + S - 1
  · have hle : eLo ≤ Nat.log 2 w := Nat.le_log_of_pow_le (by norm_num) hlo
    refine ⟨⟨Nat.log 2 w - eLo, by omega⟩, ?_, ?_⟩
    · simp only
      rw [show eLo + (Nat.log 2 w - eLo) = Nat.log 2 w by omega]
      exact Nat.pow_log_le_self 2 hw0
    · simp only
      rw [show eLo + (Nat.log 2 w - eLo) = Nat.log 2 w by omega, ← pow_succ']
      exact (Nat.lt_pow_succ_log_self (by norm_num) w).le
  · push Not at hl
    have hge : 2 ^ (eLo + S) ≤ w := by
      have := Nat.pow_log_le_self 2 hw0
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) this
    refine ⟨⟨S - 1, by omega⟩, ?_, ?_⟩
    · simp only
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hge
    · simp only
      rw [← pow_succ']
      rw [show eLo + (S - 1) + 1 = eLo + S by omega]
      exact hhi

/-- **The generic map.** -/
theorem gen_exists (n a eLo S R tlo thi : ℕ) (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (h1 : 1 ≤ tlo) (hlo : 2 ^ eLo ≤ tlo) (hS : 1 ≤ S) (hhi : 16 * thi ≤ 2 ^ (eLo + S))
    (ha : eLo + S + 1 ≤ a)
    (hst1 : 2 ^ 47 * ((n : ℝ) + thi) * (thi : ℝ) ^ 3 ≤ ((2 ^ a : ℕ) : ℝ) ^ 4)
    (hsum : (∑ t ∈ Icc tlo thi, ((n.choose t : ℕ) : ℝ) *
      (2 * Real.exp (-((2 ^ a : ℕ) * δ t ^ 2 / 2)))) < 1) :
    ∃ D : GenData n a eLo S R, ∀ X : Fin n → Bool, tlo ≤ wt X → wt X ≤ thi →
      |∑ p, tableSign (D.row X p)| ≤ (2 ^ a : ℕ) * ((7 / 8) ^ R + δ (wt X)) := by
  have hpowa : 2 ^ (eLo + S) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, hf1⟩ := stage1 n (2 ^ a) thi Nat.one_le_two_pow (by omega) hst1
  have h2 : ∀ i : Fin S, ∃ gates : Fin (gG a eLo S i) → Fin (2 ^ (a - (eLo + i) - 1)) →
      Fin (2 ^ a), ∀ z : Fin (2 ^ a) → Bool, 2 ^ (eLo + i) ≤ wt z → wt z ≤ 2 * 2 ^ (eLo + i) →
        gG a eLo S i ≤ 8 * (univ.filter fun g => odd2 (gates g) z = true).card :=
    fun i => stage2_pow a (eLo + i) (by have := i.2; omega)
  choose f2 hf2 using h2
  let od : (Fin n → Bool) → (i : Fin S) → Fin (gG a eLo S i) → Bool :=
    fun X i g => odd2 (f2 i g) (z1 f1 X)
  have hsum' : (∑ t ∈ Icc tlo thi, (((Fintype.card (Fin n)).choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * δ t ^ 2 / 2)))) < 1 := by
    rw [Fintype.card_fin]
    exact hsum
  obtain ⟨f3, hf3⟩ := stage3 (G := gG a eLo S) R (2 ^ a) od tlo thi δ hδ hsum'
  refine ⟨⟨f1, f2, f3⟩, fun X hX1 hX2 => ?_⟩
  have hX := hf3 X hX1 hX2
  -- the weight of the first layer
  obtain ⟨hw1, hw2⟩ := wt_z1_of_img f1 X (hf1 X (by omega) hX2)
  obtain ⟨i₀, hi1, hi2⟩ := scale_of_weight eLo S (wt (z1 f1 X)) hS (by omega) (by omega)
  have hmu0 := mu_nonneg R od X
  have hmu1 : mu R od X ≤ (7 / 8) ^ R :=
    mu_le R od X i₀ (Nat.pos_of_ne_zero (NeZero.ne _)) (hf2 i₀ (z1 f1 X) hi1 hi2)
  have hrow : (∑ p, tableSign ((⟨f1, f2, f3⟩ : GenData n a eLo S R).row X p)) =
      ∑ p, tableSign (row3 od (f3 p) X) := rfl
  rw [hrow]
  have hv : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := Nat.cast_nonneg _
  calc |∑ p, tableSign (row3 od (f3 p) X)|
      ≤ |(∑ p, tableSign (row3 od (f3 p) X)) - (2 ^ a : ℕ) * mu R od X| +
          |((2 ^ a : ℕ) : ℝ) * mu R od X| := by
        have := abs_add_le ((∑ p, tableSign (row3 od (f3 p) X)) - (2 ^ a : ℕ) * mu R od X)
          (((2 ^ a : ℕ) : ℝ) * mu R od X)
        rwa [sub_add_cancel] at this
    _ ≤ (2 ^ a : ℕ) * δ (wt X) + (2 ^ a : ℕ) * (7 / 8) ^ R := by
        refine add_le_add hX ?_
        rw [abs_of_nonneg (mul_nonneg hv hmu0)]
        exact mul_le_mul_of_nonneg_left hmu1 hv
    _ = (2 ^ a : ℕ) * ((7 / 8) ^ R + δ (wt X)) := by ring

end

end Thm6B

end SelectiveLookup
