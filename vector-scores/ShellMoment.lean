module
public import Mathlib

@[expose] public section
namespace VectorScores
open Finset

private theorem shell_choose_bound {n r j : ℕ} (hn : 0 < n) (hr : r ≤ n) (hj : j ≤ r) :
    ((n - j).choose (r - j) : ℝ) ≤ (n.choose r : ℝ) * ((r : ℝ) / n) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : ((n - (j + 1)).choose (r - (j + 1)) : ℝ) * ↑(n - j) =
        ((n - j).choose (r - j) : ℝ) * ↑(r - j) := by
      have h := Nat.choose_mul (n := n - j) (k := r - j) (s := 1) (by omega)
      rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub, Nat.sub_sub, mul_comm (n - j)] at h
      exact_mod_cast h.symm
    have hpos : (0 : ℝ) < ↑(n - j) := by exact_mod_cast (show 0 < n - j by omega)
    have hratio : (↑(r - j) : ℝ) ≤ (r : ℝ) / n * ↑(n - j) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < n),
        Nat.cast_sub (show j ≤ r by omega), Nat.cast_sub (show j ≤ n by omega)]
      nlinarith [mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ n by exact_mod_cast hr)
        (Nat.cast_nonneg (α := ℝ) j)]
    rw [pow_succ, ← mul_assoc]
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [he, mul_assoc]
    exact mul_le_mul (ih (by omega)) hratio (by positivity) (by positivity)

variable {α : Type*} [DecidableEq α]

private theorem shell_contains_bound {S J : Finset α} {r : ℕ}
    (hn : 0 < S.card) (hr : r ≤ S.card) (hJ : J ⊆ S) (hj : J.card ≤ r) :
    (((S.powersetCard r).filter fun V => J ⊆ V).card : ℝ) ≤
      ((S.powersetCard r).card : ℝ) * ((r : ℝ) / S.card) ^ J.card := by
  have hc : ((S.powersetCard r).filter fun V => J ⊆ V).card ≤
      ((S \ J).powersetCard (r - J.card)).card := by
    apply card_le_card_of_injOn (fun V => V \ J)
    · intro V hV
      obtain ⟨hv, h⟩ := mem_filter.mp hV
      obtain ⟨hs, he⟩ := mem_powersetCard.mp hv
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _), by
        rw [card_sdiff_of_subset h, he]⟩
    · intro V hV W hW he
      simpa only [sdiff_union_of_subset (mem_filter.mp hV).2,
        sdiff_union_of_subset (mem_filter.mp hW).2] using congrArg (fun A => A ∪ J) he
  rw [card_powersetCard, card_sdiff_of_subset hJ] at hc
  rw [card_powersetCard]
  exact le_trans (by exact_mod_cast hc) (shell_choose_bound hn hr hj)

/-- Fixed first mode; the second mode ranges over the entire shell. -/
theorem shell_moment_fixed {S U : Finset α} {r : ℕ} (hn : 0 < S.card)
    (hU : U ∈ S.powersetCard r) :
    ∑ V ∈ S.powersetCard r, (2 : ℝ) ^ (U ∩ V).card ≤
      ((S.powersetCard r).card : ℝ) * (1 + (r : ℝ) / S.card) ^ r := by
  obtain ⟨hu, he⟩ := mem_powersetCard.mp hU
  have hr : r ≤ S.card := he ▸ card_le_card hu
  have expand (V : Finset α) : (2 : ℝ) ^ (U ∩ V).card =
      ∑ J ∈ U.powerset, if J ⊆ V then (1 : ℝ) else 0 := by
    have h : U.powerset.filter (fun J => J ⊆ V) = (U ∩ V).powerset := by
      ext J
      simp only [mem_filter, mem_powerset, subset_inter_iff]
    rw [sum_boole, h, card_powerset]
    norm_cast
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ J ∈ U.powerset, ((S.powersetCard r).card : ℝ) * ((r : ℝ) / S.card) ^ J.card := by
      refine sum_le_sum fun J hJ => ?_
      rw [sum_boole]
      have h := mem_powerset.mp hJ
      exact shell_contains_bound hn hr (h.trans hu) ((card_le_card h).trans_eq he)
    _ = _ := by
      rw [← mul_sum]
      have h := prod_one_add (f := fun _ : α => (r : ℝ) / S.card) U
      simp only [prod_const, he] at h
      rw [h]

/-- Independent uniform modes, including equal pairs, with denominators cleared. -/
theorem shell_moment (S : Finset α) (r : ℕ) (hn : 0 < S.card) :
    ∑ U ∈ S.powersetCard r, ∑ V ∈ S.powersetCard r, (2 : ℝ) ^ (U ∩ V).card ≤
      ((S.powersetCard r).card : ℝ) ^ 2 * (1 + (r : ℝ) / S.card) ^ r := by
  refine (sum_le_sum fun _ hU => shell_moment_fixed hn hU).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, sq]

end VectorScores
