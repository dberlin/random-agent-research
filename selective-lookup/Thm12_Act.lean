module

public import Thm12_RegNum

/-!
# Theorem 12: the active entries of a table

`Thm12.Data.card_act_ge_wt` (`R · wtT y` entries are active) and
`Thm12.Data.card_act_ge_third` (`R · M / 3` entries are active once the weight
of the table lies in the window of one table scale, because then a third of the
rows of that scale's map are odd).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (wt Yt)

/-- The sum of the signs of a vector. -/
theorem sum_tableSign_eq {v : ℕ} (z : Fin v → Bool) :
    ∑ p : Fin v, tableSign (z p) = (v : ℝ) - 2 * wt z := by
  classical
  have hcards : (univ.filter fun p : Fin v => z p = true).card +
      (univ.filter fun p : Fin v => z p = false).card = v := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin v)))
      (p := fun p => z p = true)
    have h2 : (univ.filter fun p : Fin v => ¬ z p = true) =
        univ.filter fun p : Fin v => z p = false := by
      refine filter_congr fun p _ => ?_
      simp
    rw [h2] at h
    simpa using h
  have h : ∑ p : Fin v, tableSign (z p) =
      ∑ p ∈ univ.filter fun p => z p = true, tableSign (z p) +
        ∑ p ∈ univ.filter fun p => z p = false, tableSign (z p) := by
    have h2 : (univ.filter fun p : Fin v => ¬ z p = true) =
        univ.filter fun p : Fin v => z p = false := by
      refine filter_congr fun p _ => ?_
      simp
    rw [← h2]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ p ∈ univ.filter fun p : Fin v => z p = true, tableSign (z p) =
      -((univ.filter fun p : Fin v => z p = true).card : ℝ) := by
    rw [sum_congr rfl fun p hp => show tableSign (z p) = (-1 : ℝ) by
      rw [(mem_filter.mp hp).2]; rfl]
    rw [sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ p ∈ univ.filter fun p : Fin v => z p = false, tableSign (z p) =
      ((univ.filter fun p : Fin v => z p = false).card : ℝ) := by
    rw [sum_congr rfl fun p hp => show tableSign (z p) = (1 : ℝ) by
      rw [(mem_filter.mp hp).2]; rfl]
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [h, h1, h2]
  have hw : wt z = (univ.filter fun p : Fin v => z p = true).card := rfl
  have hc : ((univ.filter fun p : Fin v => z p = true).card : ℝ) +
      ((univ.filter fun p : Fin v => z p = false).card : ℝ) = (v : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hcards
  rw [hw]
  linarith

/-- A third of the rows are odd when the mean sign is at most `1/3`. -/
theorem wt_ge_third {v : ℕ} (z : Fin v → Bool) (hv : 0 < v)
    (h : |(∑ p : Fin v, tableSign (z p)) / (v : ℝ)| ≤ 1 / 3) :
    (v : ℝ) / 3 ≤ (wt z : ℝ) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [abs_div, abs_of_pos hv0, div_le_div_iff₀ hv0 (by norm_num)] at h
  have hS := sum_tableSign_eq z
  have h3 : ∑ p : Fin v, tableSign (z p) ≤ |∑ p : Fin v, tableSign (z p)| := le_abs_self _
  linarith

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- Every bit of the table activates `R` entries. -/
theorem card_act_ge_wt (y : Word b → Bool) : D.R * wtT y ≤ (D.act y).card := by
  rw [D.card_act_eq y]
  have h : wtT y = wt (Yt y) := (Thm6B.wt_Yt y).symm
  rw [h]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- A table whose weight lies in the window of a table scale activates a third
of the entries of that scale. -/
theorem card_act_ge_third (y : Word b → Bool) (j : Fin D.JT) (W T : ℕ)
    (hv : 0 < (D.tm j).v) (hCt : (2 : ℝ) ^ b / ((D.tm j).v : ℝ) ≤ (D.Ct j : ℝ))
    (hW : W ≤ wt (Yt y)) (hT : wt (Yt y) ≤ T)
    (hmap : ∀ X : Fin (2 ^ b) → Bool, W ≤ wt X → wt X ≤ T →
      |(∑ p : Fin (D.tm j).v, tableSign (mapVal (D.tm j).f (D.tm j).h X p)) /
        ((D.tm j).v : ℝ)| ≤ 1 / 3) :
    (D.R : ℝ) * ((2 : ℝ) ^ b / 3) ≤ ((D.act y).card : ℝ) := by
  classical
  set z : Fin (D.tm j).v → Bool := fun q => mapVal (D.tm j).f (D.tm j).h (Yt y) q with hz
  have hthird : ((D.tm j).v : ℝ) / 3 ≤ (wt z : ℝ) := wt_ge_third z hv (hmap _ hW hT)
  have hv0 : (0 : ℝ) < ((D.tm j).v : ℝ) := by exact_mod_cast hv
  have hmul : (2 : ℝ) ^ b / 3 ≤ (D.Ct j : ℝ) * (wt z : ℝ) := by
    calc (2 : ℝ) ^ b / 3 = ((2 : ℝ) ^ b / ((D.tm j).v : ℝ)) * (((D.tm j).v : ℝ) / 3) := by
          field_simp
      _ ≤ (D.Ct j : ℝ) * (wt z : ℝ) := by
          refine mul_le_mul hCt hthird (by positivity) ?_
          exact le_trans (by positivity) hCt
  have hsum : (D.Ct j : ℝ) * (wt z : ℝ) ≤
      ((∑ j' : Fin D.JT, D.Ct j' * wt (fun q : Fin (D.tm j').v =>
        mapVal (D.tm j').f (D.tm j').h (Yt y) q) : ℕ) : ℝ) := by
    have h1 : D.Ct j * wt z ≤ ∑ j' : Fin D.JT, D.Ct j' * wt (fun q : Fin (D.tm j').v =>
        mapVal (D.tm j').f (D.tm j').h (Yt y) q) := by
      exact single_le_sum (f := fun j' => D.Ct j' * wt (fun q : Fin (D.tm j').v =>
        mapVal (D.tm j').f (D.tm j').h (Yt y) q)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact_mod_cast h1
  rw [D.card_act_eq y]
  push_cast
  have hR : (0 : ℝ) ≤ (D.R : ℝ) := Nat.cast_nonneg _
  have hwt : (0 : ℝ) ≤ (wt (Yt y) : ℝ) := Nat.cast_nonneg _
  have hstep : (2 : ℝ) ^ b / 3 ≤ (wt (Yt y) : ℝ) + ∑ j' : Fin D.JT, (D.Ct j' : ℝ) *
      (wt (fun q : Fin (D.tm j').v => mapVal (D.tm j').f (D.tm j').h (Yt y) q) : ℝ) := by
    push_cast at hsum
    linarith
  exact mul_le_mul_of_nonneg_left hstep hR

end Data

/-! ### The bad fraction of one configuration -/

/-- The bad fraction in the shape `Thm12.Data.net_of_data'` consumes, bounded by
two powers of two: the sampling saving `R' g / 2` and the rank saving `E`. -/
theorem qval_le (d k g j R' E : ℕ) (hjd : 2 * (j * (d + 1)) ≤ R' * g)
    (hE : j * (j + 1) / 2 + (4 * d + 6) + E ≤ (k - 1) * j) :
    ((2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
      2 ^ ((k - 1) * j) ≤ (1 / 2 : ℝ) ^ (R' * g / 2) + (1 / 2 : ℝ) ^ E := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hhalf : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = 1 / 2 ^ m := fun m => by
    rw [div_pow, one_pow]
  -- the first term
  have hjd2 : j * d ≤ R' * g / 2 := by
    have h : 2 * (j * d) ≤ R' * g := le_trans (by nlinarith) hjd
    omega
  have hfirst : (2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g / 2 ^ ((k - 1) * j) ≤
      (1 / 2 : ℝ) ^ (R' * g / 2) := by
    have hle : (2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g / 2 ^ ((k - 1) * j) ≤
        (2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g := by
      refine div_le_self (by positivity) ?_
      exact one_le_pow₀ (by norm_num)
    refine hle.trans ?_
    have hpow : (1 / 2 ^ R' : ℝ) ^ g = 1 / 2 ^ (R' * g) := by
      rw [div_pow, one_pow, ← pow_mul]
    rw [hpow, hhalf]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp : j * d + R' * g / 2 ≤ R' * g := by omega
    calc (2 : ℝ) ^ (j * d) * 2 ^ (R' * g / 2) = 2 ^ (j * d + R' * g / 2) := by
          rw [pow_add]
      _ ≤ 2 ^ (R' * g) := pow_le_pow_right₀ (by norm_num) hexp
      _ = 1 * 2 ^ (R' * g) := (one_mul _).symm
  -- the second term
  have hsecond : (2 : ℝ) ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6) / 2 ^ ((k - 1) * j) ≤
      (1 / 2 : ℝ) ^ E := by
    rw [hhalf, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ) ^ (j * (j + 1) / 2 + (4 * d + 6)) * 2 ^ E
        = 2 ^ (j * (j + 1) / 2 + (4 * d + 6) + E) := by rw [← pow_add]
      _ ≤ 2 ^ ((k - 1) * j) := pow_le_pow_right₀ (by norm_num) hE
      _ = 1 * 2 ^ ((k - 1) * j) := (one_mul _).symm
  rw [add_div]
  exact add_le_add hfirst hsecond

/-- The rank saving when the kernel threshold is reached (`j = k`). -/
theorem save_of_sq (k d E : ℕ) (h : 2 * (4 * d + 6) + 2 * E + 3 * k ≤ k * k) :
    k * (k + 1) / 2 + (4 * d + 6) + E ≤ (k - 1) * k := by
  have h1 : k * (k + 1) / 2 ≤ (k * k + k) / 2 := by
    refine Nat.div_le_div_right ?_
    nlinarith
  have hk : 3 * k ≤ k * k := by omega
  have hk1 : 1 ≤ k := by nlinarith
  have h2 : (k - 1) * k = k * k - k := by
    rw [Nat.sub_mul, one_mul]
  have h3 : (k * k + k) / 2 + (4 * d + 6) + E ≤ k * k - k := by
    have h4 : 2 * ((k * k + k) / 2) ≤ k * k + k := Nat.mul_div_le _ 2 |>.trans_eq rfl
    omega
  omega

/-- The rank saving when the sampling threshold is reached (`j < k`). -/
theorem save_of_lin (k j d E : ℕ) (hjk : j + 1 ≤ k) (h : 2 * (4 * d + 6) + 2 * E ≤ j * (k - 2)) :
    j * (j + 1) / 2 + (4 * d + 6) + E ≤ (k - 1) * j := by
  have h1 : j * (j + 1) / 2 ≤ j * k / 2 := by
    refine Nat.div_le_div_right ?_
    exact Nat.mul_le_mul_left _ hjk
  have h2 : 2 * (j * k / 2) ≤ j * k := Nat.mul_div_le _ 2
  have h3 : j * (k - 2) + 2 * j ≤ j * k ∨ k ≤ 2 := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exact Or.inr (by omega)
    · refine Or.inl ?_
      have : j * (k - 2) + j * 2 = j * k := by
        rw [← Nat.mul_add]
        congr 1
        omega
      omega
  have h4 : (k - 1) * j + j = k * j ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · refine Or.inl ?_
      have : (k - 1) * j + 1 * j = k * j := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
  have h5 : k * j = j * k := Nat.mul_comm _ _
  rcases h3 with h3 | h3
  · rcases h4 with h4 | h4
    · omega
    · subst h4; simp at h3 ⊢; omega
  · interval_cases k <;> omega

end Thm12

end

end SelectiveLookup
