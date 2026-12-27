module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MixedMargin.Transfer

open Finset

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- On a single column, the Gram equation matches every basis moment, hence the
moment of the actual scaled score. Neither the basis nor the solution needs to be unique. -/
theorem corrected_moment (H G W A : ι → ℝ) (P : ι → ν → ℝ) (α : ℝ) (c x : ν → ℝ)
    (hsolve : ∀ u, ∑ v, (∑ i, P i u * G i * P i v) * c v =
      ∑ i, P i u * (H i - α * G i))
    (hspan : ∀ i, W i * A i = ∑ u, P i u * x u) :
    ∑ i, H i * (W i * A i) = ∑ i, G i * (α + ∑ v, P i v * c v) * (W i * A i) := by
  let r (i : ι) := H i - G i * (α + ∑ v, P i v * c v)
  have orth (u : ν) : ∑ i, P i u * r i = 0 := by
    calc
      _ = ∑ i, (P i u * (H i - α * G i) -
          ∑ v, P i u * G i * P i v * c v) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [r, mul_assoc (P i u * G i), ← mul_sum]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, ← hsolve, sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ν))]
        simp only [sum_mul, sub_self]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, ∑ u, P i u * r i * x u := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sub_mul, hspan, mul_sum]
      exact sum_congr rfl fun u _ => by unfold r; ring
    _ = 0 := by
      rw [sum_comm]
      simp only [← sum_mul, orth, zero_mul, sum_const_zero]

variable [DecidableEq ι] [DecidableEq κ]

private theorem sum_charge (E : Finset ι) :
    (∑ i, if i ∈ E then (1 : ℝ) else 0) = E.card := by
  rw [sum_ite_mem univ E (fun _ => (1 : ℝ))]
  simp

/-- Downweighting loses at most one per changed row, even for unbounded negative scores. -/
private theorem restore (E : Finset ι) (W f : ι → ℝ)
    (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (hfix : ∀ i ∈ Eᶜ, W i = 1)
    (hf : ∀ i, f i ≤ 1) :
    ∑ i, f i ≤ (E.card : ℝ) + ∑ i, W i * f i := by
  rw [← sum_charge, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ E
  · rw [ite_eq_left hi]
    linarith only [(hW i).1, mul_le_mul_of_nonneg_left (hf i) (sub_nonneg.mpr (hW i).2)]
  · simp [hi, hfix i (mem_compl.mpr hi)]

variable {H G A : ι → κ → ℝ} {W : ι → ℝ} {E : Finset ι} {J : Finset κ} {L : ℝ}

/-- A retained column has a nonnegative bounded correction on `G` alone. -/
def Matched (H G A : ι → κ → ℝ) (W : ι → ℝ) (L : ℝ) (j : κ) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ L) ∧
    ∑ i, H i j * (W i * A i j) = ∑ i, G i j * w i * (W i * A i j)

/-- Charge exceptional rows and columns by cardinality, not absolute score mass. -/
theorem signed_sum_le (hH : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) (hA : ∀ i j, H i j = 1 → A i j ≤ 1)
    (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (hfix : ∀ i ∈ Eᶜ, W i = 1)
    (hL : 0 ≤ L) (hm : ∀ j ∈ Jᶜ, Matched H G A W L j) :
    (∑ i, ∑ j, H i j * A i j) ≤ (E.card : ℝ) * Fintype.card κ +
      (Fintype.card ι : ℝ) * J.card + L * ∑ i, ∑ j, G i j * max (A i j) 0 := by
  have cap (i : ι) (j : κ) : H i j * A i j ≤ 1 := by
    rcases hH i j with h | h
    · simp [h]
    · simpa only [h, one_mul] using hA i j h
  have pos (i : ι) (j : κ) : 0 ≤ G i j := by
    rcases hG i j with h | h <;> simp [h]
  have col (j : κ) : ∑ i, H i j * A i j ≤ (E.card : ℝ) +
      (Fintype.card ι : ℝ) * (if j ∈ J then 1 else 0) +
      L * ∑ i, G i j * max (A i j) 0 := by
    by_cases hj : j ∈ J
    · rw [ite_eq_left hj, mul_one]
      have h := sum_le_sum (s := univ) fun i _ => cap i j
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
      exact (h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg hL (sum_nonneg fun i _ =>
          mul_nonneg (pos i j) (le_max_right _ _))))
    rw [ite_eq_right hj, mul_zero, add_zero]
    obtain ⟨w, hw, he⟩ := hm j (mem_compl.mpr hj)
    refine (restore E W (fun i => H i j * A i j) hW hfix (fun i => cap i j)).trans ?_
    apply add_le_add_right
    simp_rw [mul_left_comm (W _) (H _ j)]
    rw [he, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hwW : w i * W i ≤ L := (mul_le_of_le_one_right (hw i).1 (hW i).2).trans (hw i).2
    calc
      _ = G i j * (w i * W i) * A i j := by ring
      _ ≤ G i j * L * max (A i j) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _)
          (mul_nonneg (pos i j) (mul_nonneg (hw i).1 (hW i).1)) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwW (pos i j)) (le_max_right _ _))
      _ = _ := by ring
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun j _ => col j).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_charge, sum_const,
    card_univ, nsmul_eq_mul, mul_comm (Fintype.card κ : ℝ), sum_comm]

variable [Nonempty ι] [Nonempty κ]

/-- Uniform means over all cells, including zeros outside each mask. -/
theorem signed_mean_le (hH : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) (hA : ∀ i j, H i j = 1 → A i j ≤ 1)
    (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (hfix : ∀ i ∈ Eᶜ, W i = 1)
    (hL : 0 ≤ L) (hm : ∀ j ∈ Jᶜ, Matched H G A W L j) :
    (∑ i, ∑ j, H i j * A i j) / ((Fintype.card ι : ℝ) * Fintype.card κ) ≤
      (E.card : ℝ) / Fintype.card ι + (J.card : ℝ) / Fintype.card κ +
      L * ((∑ i, ∑ j, G i j * max (A i j) 0) / ((Fintype.card ι : ℝ) * Fintype.card κ)) := by
  have hi : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hj : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (div_le_div_of_nonneg_right (signed_sum_le hH hG hA hW hfix hL hm)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  rw [add_div, add_div, mul_div_mul_right _ _ hj, mul_div_mul_left _ _ hi, mul_div_assoc]

/-- The signed comparison from the actual retained Gram equations and scaled columns. -/
theorem corrected_mean_le (hH : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) (hA : ∀ i j, H i j = 1 → A i j ≤ 1)
    (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (hfix : ∀ i ∈ Eᶜ, W i = 1)
    (P : ι → ν → ℝ) (α δ : ℝ) (hL : 0 ≤ α + δ)
    (hspan : ∀ j ∈ Jᶜ, ∃ x : ν → ℝ, ∀ i, W i * A i j = ∑ u, P i u * x u)
    (hsolve : ∀ j ∈ Jᶜ, ∃ c : ν → ℝ,
      (∀ u, ∑ v, (∑ i, P i u * G i j * P i v) * c v = ∑ i, P i u * (H i j - α * G i j)) ∧
      ∀ i, 0 ≤ α + ∑ v, P i v * c v ∧ α + ∑ v, P i v * c v ≤ α + δ) :
    (∑ i, ∑ j, H i j * A i j) / ((Fintype.card ι : ℝ) * Fintype.card κ) ≤
      (E.card : ℝ) / Fintype.card ι + (J.card : ℝ) / Fintype.card κ +
      (α + δ) * ((∑ i, ∑ j, G i j * max (A i j) 0) / ((Fintype.card ι : ℝ) * Fintype.card κ)) := by
  refine signed_mean_le hH hG hA hW hfix hL fun j hj => ?_
  obtain ⟨x, hx⟩ := hspan j hj
  obtain ⟨c, hc, hw⟩ := hsolve j hj
  exact ⟨fun i => α + ∑ v, P i v * c v, hw,
    corrected_moment (fun i => H i j) (fun i => G i j) W (fun i => A i j) P α c x hc hx⟩

end MixedMargin.Transfer
