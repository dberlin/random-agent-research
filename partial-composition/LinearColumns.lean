module
public import ShareLaw

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {M T : Type}

private def weight (v : Finset M) (x : M → Bool) : ℝ :=
  1 + (∏ j ∈ v, sgn (x j)) / 2

private theorem weight_value (v : Finset M) (x : M → Bool) :
    weight v x = (if (∏ j ∈ v, sgn (x j)) = -1 then 1/3 else 1) * (3/2) := by
  have h : |∏ j ∈ v, sgn (x j)| = 1 := by simp [abs_prod, abs_sgn]
  rcases eq_or_eq_neg_of_abs_eq (by simpa using h : |∏ j ∈ v, sgn (x j)| = |(1 : ℝ)|)
    with e | e <;> norm_num [weight, e]

variable [Fintype M] [Fintype T]

private theorem weight_sum {v : Finset M} (hv : v.Nonempty) :
    ∑ x : M → Bool, weight v x = (Fintype.card (M → Bool) : ℝ) := by
  let f : M → Bool → ℝ := fun j b => if j ∈ v then sgn b else 1
  have hz : ∑ x : M → Bool, ∏ j ∈ v, sgn (x j) = 0 := by
    have e (x : M → Bool) : (∏ j, f j (x j)) = ∏ j ∈ v, sgn (x j) := by
      simp [f]
    simp_rw [← e]
    rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
    obtain ⟨j, hj⟩ := hv
    apply prod_eq_zero (mem_univ j)
    simp [f, hj, sgn]
  simp [weight, sum_add_distrib, ← sum_div, hz]

private theorem large_weight (v : Finset M) (H : T → M → Bool)
    (hk : 128 * Fintype.card M ≤ Fintype.card T) (hd : 4 ∣ Fintype.card T)
    (hp : 0 < Fintype.card T)
    (h : #{i | (∏ j ∈ v, sgn (H i j)) = -1} < Fintype.card T / 4) :
    (2 : ℝ) ^ Fintype.card M < ∏ i, weight v (H i) := by
  let d := Fintype.card T / 4
  have he : Fintype.card T = 4 * d := (Nat.mul_div_cancel' hd).symm
  have hg : 2 * Fintype.card M < d := by omega
  calc
    _ ≤ ((27 : ℝ)/16) ^ (2 * Fintype.card M) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ < (27/16 : ℝ) ^ d := pow_lt_pow_right₀ (by norm_num) hg
    _ = (1/3 : ℝ) ^ d * (3/2 : ℝ) ^ Fintype.card T := by
      rw [he, pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := by
      simp only [weight_value, prod_mul_distrib, ← prod_filter, prod_const, card_univ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le)
        (by positivity)

/-- Existence of columns giving every nonempty row parity relative distance at least 1/4. -/
theorem exists_columns (M T : Type) [Fintype M] [Fintype T]
    (hk : 128 * Fintype.card M ≤ Fintype.card T) (hd : 4 ∣ Fintype.card T)
    (hp : 0 < Fintype.card T) :
    ∃ H : T → M → Bool, ∀ v : Finset M, v.Nonempty →
      Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (H i j)) = -1} := by
  let V := (univ : Finset M).powerset.erase ∅
  have total (v : Finset M) (hv : v ∈ V) :
      ∑ H : T → M → Bool, ∏ i, weight v (H i) = (Fintype.card (T → M → Bool) : ℝ) := by
    have hn := nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1
    rw [← Fintype.prod_sum (κ := fun _ => M → Bool) (fun _ => weight v)]
    simp only [weight_sum hn, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  by_contra! bad
  have lt : (∑ _ : T → M → Bool, (2 : ℝ) ^ Fintype.card M) <
      ∑ H : T → M → Bool, ∑ v ∈ V, ∏ i, weight v (H i) := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun H _ => ?_
    obtain ⟨v, hv, h⟩ := bad H
    refine (large_weight v H hk hd hp h).trans_le
      (single_le_sum (f := fun w => ∏ i, weight w (H i)) (s := V) ?_ (a := v) ?_)
    · intro w _
      apply prod_nonneg; intro i _; rw [weight_value]; split <;> norm_num
    · exact mem_erase.mpr ⟨hv.ne_empty, mem_powerset.mpr (subset_univ _)⟩
  have bound : (V.card : ℝ) ≤ 2 ^ Fintype.card M := by
    exact_mod_cast (show V.card ≤ 2 ^ Fintype.card M by
      simpa only [card_powerset, card_univ] using card_le_card
        (erase_subset (∅ : Finset M) (univ : Finset M).powerset))
  rw [sum_comm, sum_congr rfl total, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, mul_comm] at lt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right bound (by positivity))) lt

#check exists_columns
#print axioms exists_columns
end
end PartialComposition.Secret.Linear
