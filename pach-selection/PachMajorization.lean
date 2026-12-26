module

public import Mathlib

@[expose] public section

namespace PachSelection

open Finset

variable {d : ℕ} {W : Fin d → Fin d → ℝ} {z : Fin d → ℝ} {ε : ℝ}

/-- For any set of `k.val + 1` rows the additive loss is at most `ε * z k`.
The selected column masses are at most one, so centering at `z k` gives the
worst possible cost by taking the full negative part of the centered weights. -/
theorem substochastic_rows_additive
    (hW : ∀ j i, 0 ≤ W j i) (hrow : ∀ j, ∑ i, W j i ≤ 1)
    (hcol : ∀ i, ∑ j, W j i ≤ 1) (hmass : (d : ℝ) - ε ≤ ∑ j, ∑ i, W j i)
    (hz : ∀ i, 0 ≤ z i) (hmono : Monotone z)
    (s : Finset (Fin d)) (k : Fin d) (hs : s.card = k.val + 1) :
    (∑ i ∈ Iic k, z i) - ε * z k ≤ ∑ j ∈ s, ∑ i, W j i * z i := by
  let q (i : Fin d) := ∑ j ∈ s, W j i
  have hq0 (i) : 0 ≤ q i := sum_nonneg fun j _ => hW j i
  have hq1 (i) : q i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => hW j i)).trans (hcol i)
  have hdef : ∑ j ∈ s, (1 - ∑ i, W j i) ≤ ε := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun j _ _ => sub_nonneg.mpr (hrow j))).trans ?_
    rw [sum_sub_distrib]
    simpa using (sub_le_comm.mp hmass)
  have hq : (s.card : ℝ) - ε ≤ ∑ i, q i := by
    rw [sum_sub_distrib] at hdef
    unfold q
    rw [sum_comm]
    simpa using (sub_le_comm.mp hdef)
  have hcenter : ∑ i ∈ Iic k, (z i - z k) ≤ ∑ i, q i * (z i - z k) := by
    calc
      _ ≤ ∑ i ∈ Iic k, q i * (z i - z k) := by
        refine sum_le_sum fun i hi => ?_
        simpa using mul_le_mul_of_nonpos_right (hq1 i)
          (sub_nonpos.mpr (hmono (mem_Iic.mp hi)))
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ hi => ?_
        exact mul_nonneg (hq0 i) (sub_nonneg.mpr (hmono (le_of_not_ge (mt mem_Iic.mpr hi))))
  have hcard : (Iic k).card = s.card := (Fin.card_Iic k).trans hs.symm
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, hcard] at hcenter
  rw [sum_comm]
  simp only [← sum_mul]
  change _ ≤ ∑ i, q i * z i
  linarith only [hcenter, mul_le_mul_of_nonneg_right hq (hz k)]

/-- Any set of rows, including the rows with smallest outputs, dominates
`1 - ε` times the equally long input prefix. No sorting of outputs is needed. -/
theorem substochastic_rows_sum_le
    (hW : ∀ j i, 0 ≤ W j i) (hrow : ∀ j, ∑ i, W j i ≤ 1)
    (hcol : ∀ i, ∑ j, W j i ≤ 1) (hmass : (d : ℝ) - ε ≤ ∑ j, ∑ i, W j i)
    (hz : ∀ i, 0 ≤ z i) (hmono : Monotone z)
    (s : Finset (Fin d)) :
    (1 - ε) * (∑ i : Fin d with i.val < s.card, z i) ≤ ∑ j ∈ s, ∑ i, W j i * z i := by
  have hε : 0 ≤ ε := by
    have htotal := sum_le_sum (s := univ) (fun j _ => hrow j)
    have hbound : (d : ℝ) - ε ≤ d := by simpa using hmass.trans htotal
    linarith
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hsd : s.card ≤ d := by simpa using card_le_univ s
  have hpos := hs.card_pos
  let k : Fin d := ⟨s.card - 1, by omega⟩
  have hk : s.card = k.val + 1 := by dsimp [k]; omega
  have hp : (univ.filter fun i : Fin d => i.val < s.card) = Iic k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, hk, Nat.lt_succ_iff]
  rw [hp]
  have hle : z k ≤ ∑ i ∈ Iic k, z i :=
    single_le_sum (fun i _ => hz i) (mem_Iic.mpr le_rfl)
  refine le_trans ?_ (substochastic_rows_additive hW hrow hcol hmass hz hmono s k hk)
  rw [sub_mul, one_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hle hε) _

/-- Summation by parts: decreasing nonnegative slopes preserve nonnegative
prefix sums in the weighted total. -/
theorem sum_mul_nonneg_of_prefix {x a : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ ∑ j ∈ Iic i, x j) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ i, a i * x i := by
  suffices aux : ∀ (s : Finset (Fin d)) (b : ℝ),
      (∀ i ∈ s, Iic i ⊆ s) → (∀ i ∈ s, b ≤ a i) →
      b * (∑ i ∈ s, x i) ≤ ∑ i ∈ s, a i * x i by
    simpa using aux univ 0 (fun _ _ => subset_univ _) (fun i _ => ha0 i)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hlt ih =>
    intro b hdown hb
    have hk : k ∉ s := fun h => lt_irrefl k (hlt k h)
    have heq : insert k s = Iic k := by
      refine Subset.antisymm ?_ (hdown k (mem_insert_self _ _))
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_Iic.mpr le_rfl
      · exact mem_Iic.mpr (hlt i hi).le
    have hdown' : ∀ i ∈ s, Iic i ⊆ s := by
      intro i hi j hj
      have hj' := hdown i (mem_insert_of_mem hi) hj
      exact (mem_insert.mp hj').resolve_left (ne_of_lt ((mem_Iic.mp hj).trans_lt (hlt i hi)))
    have htot : 0 ≤ ∑ i ∈ insert k s, x i := by rw [heq]; exact hx k
    refine (mul_le_mul_of_nonneg_right (hb k (mem_insert_self _ _)) htot).trans ?_
    rw [sum_insert hk, sum_insert hk, mul_add]
    exact add_le_add_right (ih (a k) hdown' (fun i hi => ha (hlt i hi).le)) _

/-- Weighted comparison for any row ordering, in particular increasing output order. -/
theorem substochastic_weighted_nonneg
    (hW : ∀ j i, 0 ≤ W j i) (hrow : ∀ j, ∑ i, W j i ≤ 1)
    (hcol : ∀ i, ∑ j, W j i ≤ 1) (hmass : (d : ℝ) - ε ≤ ∑ j, ∑ i, W j i)
    (hz : ∀ i, 0 ≤ z i) (hmono : Monotone z)
    {a : Fin d → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ j, a j * ((∑ i, W j i * z i) - (1 - ε) * z j) := by
  refine sum_mul_nonneg_of_prefix (fun k => ?_) ha ha0
  rw [sum_sub_distrib, ← mul_sum, sub_nonneg]
  have hp : (univ.filter fun i : Fin d => i.val < (Iic k).card) = Iic k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Fin.card_Iic,
      Nat.lt_succ_iff]
  simpa only [hp] using substochastic_rows_sum_le hW hrow hcol hmass hz hmono (Iic k)

/-- The logarithmic tangent comparison, allowing any increasing sequence of
nonnegative shifts. Zero shifts give the unshifted product comparison. -/
theorem substochastic_shifted_prod_le
    (hW : ∀ j i, 0 ≤ W j i) (hrow : ∀ j, ∑ i, W j i ≤ 1)
    (hcol : ∀ i, ∑ j, W j i ≤ 1) (hmass : (d : ℝ) - ε ≤ ∑ j, ∑ i, W j i)
    (hε : ε < 1) (hz : ∀ i, 0 < z i) (hmono : Monotone z)
    {β b : Fin d → ℝ} (hβ : ∀ j, β j = ∑ i, W j i * z i) (hord : Monotone β)
    (hb : ∀ i, 0 ≤ b i) (hbord : Monotone b) :
    ∏ i, ((1 - ε) * z i + b i) ≤ ∏ i, (β i + b i) := by
  have hz0 (i) := (hz i).le
  have hβpos (j : Fin d) : 0 < β j := by
    have h := substochastic_rows_sum_le hW hrow hcol hmass hz0 hmono {j}
    rw [sum_singleton, ← hβ] at h
    refine lt_of_lt_of_le (mul_pos (sub_pos.mpr hε) ?_) h
    refine sum_pos (fun i _ => hz i) ?_
    exact ⟨⟨0, Nat.zero_lt_of_lt j.isLt⟩, by simp⟩
  have hL (i) := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hε) (hz i)) (hb i)
  have hR (i) := add_pos_of_pos_of_nonneg (hβpos i) (hb i)
  have ha : Antitone (fun i => (β i + b i)⁻¹) := by
    intro i j hij
    simpa only [one_div] using
      one_div_le_one_div_of_le (hR i) (add_le_add (hord hij) (hbord hij))
  have hw := substochastic_weighted_nonneg hW hrow hcol hmass hz0 hmono ha
    (fun i => (inv_pos.mpr (hR i)).le)
  simp only [← hβ] at hw
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hL i)) (prod_pos (fun i _ => hR i))).mp
  rw [Real.log_prod (fun i _ => (hL i).ne'), Real.log_prod (fun i _ => (hR i).ne'),
    ← sub_nonneg, ← sum_sub_distrib]
  refine hw.trans (sum_le_sum fun i _ => ?_)
  have ht := Real.log_le_sub_one_of_pos (div_pos (hL i) (hR i))
  rw [Real.log_div (hL i).ne' (hR i).ne'] at ht
  have he : (β i + b i)⁻¹ * (β i - (1 - ε) * z i) =
      1 - ((1 - ε) * z i + b i) / (β i + b i) := by
    field_simp [(hR i).ne']
    ring
  rw [he]
  linarith only [ht]

/-- Mixed spectral factors: the first `r` terms are linear, the rest affine.
This also covers `r = 0` and `r ≥ d`. -/
theorem substochastic_mixed_prod_le
    (hW : ∀ j i, 0 ≤ W j i) (hrow : ∀ j, ∑ i, W j i ≤ 1)
    (hcol : ∀ i, ∑ j, W j i ≤ 1) (hmass : (d : ℝ) - ε ≤ ∑ j, ∑ i, W j i)
    (hε : ε < 1) (hz : ∀ i, 0 < z i) (hmono : Monotone z)
    {β : Fin d → ℝ} (hβ : ∀ j, β j = ∑ i, W j i * z i) (hord : Monotone β)
    (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ i : Fin d, if i.val < r then t * ((1 - ε) * z i) else 1 + t ^ 2 * ((1 - ε) * z i)) ≤
      ∏ i : Fin d, if i.val < r then t * β i else 1 + t ^ 2 * β i := by
  let b (i : Fin d) : ℝ := if i.val < r then 0 else (t ^ 2)⁻¹
  let u (i : Fin d) : ℝ := if i.val < r then t else t ^ 2
  have hb (i) : 0 ≤ b i := by unfold b; split <;> positivity
  have hbord : Monotone b := by
    intro i j hij
    by_cases hi : i.val < r
    · simpa only [b, ite_eq_left hi] using hb j
    · have hj : ¬j.val < r := fun hj => hi (lt_of_le_of_lt hij hj)
      simp only [b, ite_eq_right hi, ite_eq_right hj, le_refl]
  have hu : 0 ≤ ∏ i, u i := by
    refine prod_nonneg fun i _ => ?_
    unfold u
    split <;> positivity
  have hf (i : Fin d) (x : ℝ) : (if i.val < r then t * x else 1 + t ^ 2 * x) =
      u i * (x + b i) := by
    by_cases hi : i.val < r
    · simp [u, b, hi]
    · simp [u, b, hi, mul_add, (pow_ne_zero 2 ht.ne'), add_comm]
  simp only [hf, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (substochastic_shifted_prod_le hW hrow hcol hmass hε hz hmono hβ hord hb hbord) hu

end PachSelection
