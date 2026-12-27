module

public import Mathlib

/-!
# Theorem 6, linear layers: counting Boolean vectors by weight

`wt X` is the Hamming weight of a Boolean vector. The number of vectors of
weight `t` is `binom n t` (`card_wt_eq`), and the number of vectors of weight at
most `T ≥ 1` is at most `e^T ((n + T)/T)^T` (`card_wt_le`), the binomial bound
used for every union bound of the linear layers.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

/-- The Hamming weight of a Boolean vector. -/
def wt {α : Type} [Fintype α] (X : α → Bool) : ℕ := (univ.filter fun a => X a = true).card

theorem wt_le_card {α : Type} [Fintype α] (X : α → Bool) : wt X ≤ Fintype.card α := by
  unfold wt
  exact (card_filter_le _ _).trans (le_of_eq card_univ)

theorem card_wt_eq {α : Type} [Fintype α] [DecidableEq α] (t : ℕ) :
    (univ.filter fun X : α → Bool => wt X = t).card = (Fintype.card α).choose t := by
  rw [← card_univ, ← card_powersetCard t (univ : Finset α)]
  refine Finset.card_nbij' (fun X => univ.filter fun a => X a = true)
    (fun S a => decide (a ∈ S)) ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_coe, mem_filter] at hX
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hX.2⟩
  · intro S hS
    rw [mem_coe, mem_powersetCard] at hS
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold wt
    rw [← hS.2]
    congr 1
    ext a
    simp
  · intro X _
    funext a
    simp
  · intro S _
    ext a
    simp

/-- The binomial tail: `∑_{t ≤ T} binom n t ≤ e^T ((n+T)/T)^T` for `T ≥ 1`. -/
theorem sum_choose_le (n T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ)) ≤ Real.exp T * (((n : ℝ) + T) / T) ^ T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set q : ℝ := (T : ℝ) / ((n : ℝ) + T) with hq
  have hnT : (0 : ℝ) < (n : ℝ) + T := by positivity
  have hq0 : 0 < q := div_pos hT0 hnT
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hnT]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- each term
  have h1 : ∀ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ) * q ^ T ≤ ((n.choose t : ℕ) : ℝ) * q ^ t := by
    intro t ht
    have : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 this) (Nat.cast_nonneg _)
  have h2 : (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ) * q ^ t) ≤ (q + 1) ^ n := by
    have hsub : range (T + 1) ⊆ range (T + n + 1) := by
      intro t ht
      simp only [mem_range] at ht ⊢
      omega
    calc (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ) * q ^ t)
        ≤ ∑ t ∈ range (T + n + 1), ((n.choose t : ℕ) : ℝ) * q ^ t :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ t ∈ range (n + 1), ((n.choose t : ℕ) : ℝ) * q ^ t := by
          symm
          refine sum_subset (fun t ht => ?_) fun t ht hnt => ?_
          · simp only [mem_range] at ht ⊢
            omega
          · simp only [mem_range, not_lt] at hnt
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
      _ = (q + 1) ^ n := by
          rw [add_pow]
          refine sum_congr rfl fun t _ => ?_
          rw [one_pow, mul_one, mul_comm]
  have h3 : (q + 1) ^ n ≤ Real.exp T := by
    calc (q + 1) ^ n ≤ Real.exp q ^ n :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp q) n
      _ = Real.exp (n * q) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp T := by
          apply Real.exp_le_exp.mpr
          rw [hq, mul_div_assoc', div_le_iff₀ hnT]
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hqT : 0 < q ^ T := pow_pos hq0 T
  have key : (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ)) * q ^ T ≤ Real.exp T := by
    rw [sum_mul]
    exact (sum_le_sum h1).trans (h2.trans h3)
  have hinv : (((n : ℝ) + T) / T) ^ T = (q ^ T)⁻¹ := by
    rw [hq, ← inv_pow, inv_div]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hqT]
  exact key

theorem choose_le (n t : ℕ) (ht : 1 ≤ t) :
    ((n.choose t : ℕ) : ℝ) ≤ Real.exp t * (((n : ℝ) + t) / t) ^ t := by
  refine le_trans ?_ (sum_choose_le n t ht)
  exact single_le_sum (f := fun t => ((n.choose t : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self t))

/-- The number of Boolean vectors of weight at most `T ≥ 1`. -/
theorem card_wt_le {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (hT : 1 ≤ T) :
    (((univ.filter fun X : α → Bool => wt X ≤ T).card : ℕ) : ℝ) ≤
      Real.exp T * (((Fintype.card α : ℝ) + T) / T) ^ T := by
  have h : (univ.filter fun X : α → Bool => wt X ≤ T).card =
      ∑ t ∈ range (T + 1), (univ.filter fun X : α → Bool => wt X = t).card := by
    rw [card_eq_sum_card_fiberwise (f := wt) (t := range (T + 1))]
    · refine sum_congr rfl fun t ht => ?_
      have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
      congr 1
      ext X
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨h ▸ htT, h⟩
    · intro X hX
      rw [mem_coe, mem_filter] at hX
      rw [mem_coe, mem_range]
      omega
  rw [h]
  push_cast
  simp_rw [card_wt_eq]
  exact sum_choose_le _ T hT

/-- Log form: if `n + T ≤ A T` then the binomial bound is at most `exp (T (1 + log A))`. -/
theorem binom_bound_le (n T : ℕ) (hT : 1 ≤ T) (A : ℝ) (hA : (n : ℝ) + T ≤ A * T) :
    Real.exp T * (((n : ℝ) + T) / T) ^ T ≤ Real.exp (T * (1 + Real.log A)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hpos : (0 : ℝ) < ((n : ℝ) + T) / T := by positivity
  have hle : ((n : ℝ) + T) / T ≤ A := by rwa [div_le_iff₀ hT0]
  have hA0 : 0 < A := lt_of_lt_of_le hpos hle
  calc Real.exp T * (((n : ℝ) + T) / T) ^ T ≤ Real.exp T * A ^ T :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hle T) (Real.exp_pos _).le
    _ = Real.exp (T * (1 + Real.log A)) := by
        rw [mul_add, mul_one, Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hA0]
        ring_nf

end

end Thm6B

end SelectiveLookup
