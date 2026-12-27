module

public import FormulaComposition.DualMeasure
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset Polynomial

variable {k : ℕ}

def level (z : Bits k) := (univ.filter fun i => z i = true).card

def slice (w : ℕ) (p : Equiv.Perm (Fin k)) : Bits k := fun i => decide ((p i).val < w)

theorem slice_level {w : ℕ} (hw : w ≤ k) (p : Equiv.Perm (Fin k)) : level (slice w p) = w := by
  rw [level, ← card_range w]
  apply card_bij (fun i _ => (p i).val)
  · intro i hi; simpa [slice] using hi
  · intro i _ j _ h; exact p.injective (Fin.ext h)
  · intro i hi
    have hi' := mem_range.mp hi
    refine ⟨p.symm ⟨i, hi'.trans_le hw⟩, ?_, ?_⟩ <;> simp [slice, hi']

noncomputable def average (w : ℕ) (g : Bits k → ℝ) :=
  expUnif fun p : Equiv.Perm (Fin k) => g (slice w p)

def mon (T : Finset (Fin k)) (z : Bits k) := ∏ i ∈ T, boolInd (z i)

private theorem mon_swap (w : ℕ) {T : Finset (Fin k)} {i j : Fin k} (hi : i ∉ T) (hj : j ∉ T) :
    average w (mon (insert i T)) = average w (mon (insert j T)) := by
  let e := Equiv.mulRight (Equiv.swap i j)
  unfold average expUnif
  congr 1
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  have he (l : Fin k) : e p l = p (Equiv.swap i j l) := rfl
  rw [mon, mon, prod_insert hi, prod_insert hj]
  congr 1
  · simp [slice, he]
  · apply prod_congr rfl
    intro l hl
    have hli : l ≠ i := by rintro rfl; contradiction
    have hlj : l ≠ j := by rintro rfl; contradiction
    simp [slice, he, Equiv.swap_apply_of_ne_of_ne hli hlj]

private theorem mon_point (T : Finset (Fin k)) (z : Bits k) :
    ∑ j ∈ Tᶜ, mon (insert j T) z = ((level z : ℝ) - T.card) * mon T z := by
  have he : ∑ i, boolInd (z i) = (level z : ℝ) := by simp [level, boolInd]
  have ht : ∑ i ∈ T, boolInd (z i) * mon T z = T.card * mon T z := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    unfold mon
    rw [← mul_prod_erase _ _ hi, ← mul_assoc]
    cases z i <;> norm_num [boolInd]
  rw [sub_mul, ← he, sum_mul, ← sum_add_sum_compl T, ht, add_sub_cancel_left]
  exact sum_congr rfl fun j hj => by rw [mon, prod_insert (mem_compl.mp hj)]; rfl

private theorem mon_step {w : ℕ} (hw : w ≤ k) {T : Finset (Fin k)} {i : Fin k} (hi : i ∉ T) :
    average w (mon (insert i T)) = ((w : ℝ) - T.card) * average w (mon T) / (k - (T.card : ℝ)) := by
  have hk : T.card < k := by simpa using card_lt_univ_of_notMem hi
  have hp : (0 : ℝ) < k - (T.card : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hs : (Tᶜ.card : ℝ) = k - (T.card : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub hk.le]
  rw [eq_div_iff hp.ne', mul_comm _ ((k : ℝ) - T.card), ← hs, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ j ∈ Tᶜ, average w (mon (insert j T)) := sum_congr rfl fun j hj => mon_swap w hi (mem_compl.mp hj)
    _ = _ := by
      unfold average
      rw [← mean_sum Tᶜ (fun j p => mon (insert j T) (slice w p))]
      simp_rw [mon_point, slice_level hw, expUnif_mul]

theorem mon_polynomial (T : Finset (Fin k)) :
    ∃ P : ℝ[X], P.natDegree ≤ T.card ∧ ∀ w : ℕ, w ≤ k → average w (mon T) = P.eval (w : ℝ) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp [average, mon, expUnif_const]⟩
  | @insert i T hi ih =>
    obtain ⟨P, hP, he⟩ := ih
    refine ⟨C ((k - (T.card : ℝ))⁻¹) * ((X - C (T.card : ℝ)) * P), ?_, ?_⟩
    · rw [card_insert_of_notMem hi]
      have hs : (X - C (T.card : ℝ)).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact natDegree_mul_le.trans (by omega)
    · intro w hw
      rw [mon_step hw hi, he w hw, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_C]
      ring

theorem character_average (T : Finset (Fin k)) (w : ℕ) :
    average w (character T) = ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * average w (mon S) := by
  have hc (z : Bits k) : character T z = ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * mon S z := by
    have h (b) : boolSign b = -2 * boolInd b + 1 := by cases b <;> norm_num [boolSign, boolInd]
    simp only [character, h, prod_add, prod_const_one, mul_one, prod_mul_distrib, prod_const, mon]
  unfold average
  simp_rw [hc]
  rw [mean_sum T.powerset (fun S p => (-2 : ℝ) ^ S.card * mon S (slice w p))]
  simp_rw [expUnif_mul]

end FormulaComposition.Smooth.Grid
