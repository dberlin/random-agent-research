module

public import Mathlib

/-! Simultaneous projections in §7.3: selection from a finite subprobability law. -/

@[expose] public section

namespace PachSelection

open Finset

variable {R I : Type*} [Fintype R] [Fintype I] [Nonempty I]

/-- Cauchy–Schwarz in scaled square form. On good colors use the square of
`32 * a - b i`; on bad colors use that of `a - √β`. The unused positive
term on good colors and the strict cutoff on bad colors give strictness. -/
private theorem sparse_projection_cross_lt {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (b c : I → ℝ) (hc : ∀ i, c i ≤ a * b i)
    (hs : 1024 * (univ.filter fun i => √β / 32 ≤ b i).card ≤ Fintype.card I) :
    64 * ((∑ i, c i) / Fintype.card I) <
      2 * a ^ 2 + β + (∑ i, b i ^ 2) / Fintype.card I := by
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  have hpoint (i : I) : 64 * c i < a ^ 2 + β + b i ^ 2 +
      (if √β / 32 ≤ b i then 1024 * a ^ 2 else 0) := by
    split_ifs with hi
    · nlinarith only [hc i, hβ, sq_nonneg a, sq_nonneg (32 * a - b i)]
    · rcases ha.eq_or_lt with h | h
      · subst a
        nlinarith only [hc i, hβ, sq_nonneg (b i)]
      · nlinarith only [hc i, mul_lt_mul_of_pos_left (lt_of_not_ge hi) h,
          sq_nonneg (a - √β), Real.sq_sqrt hβ.le, sq_nonneg (b i)]
  have hsum := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hpoint i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter] at hsum
  simp only [sum_const, nsmul_eq_mul, card_univ] at hsum
  have hcount : 1024 * ((univ.filter fun i => √β / 32 ≤ b i).card : ℝ) ≤
      Fintype.card I := by exact_mod_cast hs
  rw [← mul_div_assoc, add_div' _ _ _ hd.ne', div_lt_div_iff_of_pos_right hd]
  linarith only [hsum, mul_le_mul_of_nonneg_right hcount (sq_nonneg a)]

/-- A positive-weight row whose second projection is large on more than
one color in 1024. The first norm `a` is common to all colors of a row.
Only upper bounds on the signed inner products `c` are needed. -/
theorem exists_simultaneous_projection_row {β : ℝ} (hβ : 0 < β)
    (w a : R → ℝ) (b c : R → I → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1) (ha : ∀ r, 0 ≤ a r)
    (hc : ∀ r i, c r i ≤ a r * b r i)
    (hcross : β / 16 ≤ ∑ r, w r * ((∑ i, c r i) / Fintype.card I))
    (ha₂ : ∑ r, w r * a r ^ 2 ≤ β)
    (hb₂ : ∑ r, w r * ((∑ i, b r i ^ 2) / Fintype.card I) ≤ β) :
    ∃ r, 0 < w r ∧ Fintype.card I <
      1024 * (univ.filter fun i => √β / 32 ≤ b r i).card := by
  have hpos : ∃ r, 0 < w r := by
    by_contra! h
    have hz (r) := (hw r).antisymm (h r)
    simp only [← hz, zero_mul, sum_const_zero] at hcross
    linarith
  by_contra! h
  have hrow (r) (hr : 0 < w r) := mul_lt_mul_of_pos_left
    (sparse_projection_cross_lt hβ (ha r) (b r) (c r) (hc r) (h r hr)) hr
  have hsum : (∑ r, w r * (64 * ((∑ i, c r i) / Fintype.card I))) <
      ∑ r, w r * (2 * a r ^ 2 + β + (∑ i, b r i ^ 2) / Fintype.card I) := by
    apply sum_lt_sum
    · intro r _
      rcases (hw r).eq_or_lt with hr | hr
      · simp [← hr]
      · exact (hrow r hr).le
    · obtain ⟨r, hr⟩ := hpos
      exact ⟨r, mem_univ _, hrow r hr⟩
  simp only [mul_add, mul_left_comm (w _) 64, mul_left_comm (w _) 2,
    sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  linarith only [hsum, hcross, ha₂, hb₂, mul_le_mul_of_nonneg_right hmass hβ.le]

end PachSelection

end
